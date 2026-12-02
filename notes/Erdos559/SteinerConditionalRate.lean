import notes.Erdos559.SteinerLayerUniformRates
import notes.Erdos559.SteinerSampling

/-!
# Comparing the single-layer and union thinning rates

For the rate substitutions and overlap errors in Lemma 5.23, Claim 7, of
Draganić and Petrova (https://arxiv.org/abs/2207.05048), let
`p=log(n)/n = 1-(1-q)^(C²)`. Suppose `z` stays between positive constant
multiples of `n^(1/2+δ)`, with `0 ≤ δ < 1/10`. Then `q/p` and the ratio
of the union rates approach the same positive constant `1/C²`; their
relative ratio approaches one. Both overlap error scales, `n^(3/2)` and
`n`, are negligible compared to `n²·(1-(1-p)^z)`. In the endpoint case
`δ=0`, the logarithm in `p` still makes the first error negligible.
-/

open Filter Real SteinerLayerUniformRates SteinerUnionRate
open scoped Topology

namespace SteinerConditionalRate

theorem single_le_union (z : ℕ) (hz : 0 < z) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    q ≤ unionRate z q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have one : (1-q)^k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
  have small := mul_le_mul_of_nonneg_right one (sub_nonneg.mpr hq1)
  unfold unionRate
  rw [pow_succ]
  linarith only [small]

theorem rate_zero {S : Type*} {l : Filter S} (n : S → ℕ) (grow : Tendsto n l atTop) :
    Tendsto (fun j => rate (n j)) l (𝓝 0) := by
  have realGrow : Tendsto (fun j => (n j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp grow
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp realGrow
  simpa only [Function.comp_def,Real.rpow_one,rate] using tiny

theorem single_ratio {S : Type*} {l : Filter S} (n : S → ℕ) (q : S → ℝ)
    (grow : Tendsto n l atTop) {b : ℕ} (hb : 0 < b) (hq : ∀j, 0 ≤ q j) (hq1 : ∀j, q j ≤ 1)
    (activation : ∀j, rate (n j) = unionRate b (q j)) :
    Tendsto (fun j => q j / rate (n j)) l (𝓝 (1/(b:ℝ))) := by
  have qSmall : Tendsto q l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hq) _ (rate_zero n grow)
    exact Eventually.of_forall fun j => (single_le_union b hb (hq j) (hq1 j)).trans_eq (activation j).symm
  have pos : ∀ᶠ j in l, 0 < q j := by
    filter_upwards [grow.eventually_ge_atTop 2] with j hj
    have den : (1:ℝ) < n j := by exact_mod_cast hj
    have ppos : 0 < rate (n j) := div_pos (Real.log_pos den) (by linarith)
    by_contra! h
    have zero := le_antisymm h (hq j)
    simp [activation j,unionRate,zero] at ppos
  have right : Tendsto q l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨qSmall,pos⟩
  apply ((RamseyBlockActivation.ratio_limit b hb).comp right).congr'
  exact Eventually.of_forall (fun j => by simp only [Function.comp_def,activation,unionRate])

theorem scaled_sum_grows {S : Type*} {l : Filter S} (n z : S → ℕ) (grow : Tendsto n l atTop)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ)
    (lower : ∀ᶠ j in l, k*(n j:ℝ)^(1/2+δ:ℝ) ≤ z j) :
    Tendsto (fun j => (n j:ℝ)^(1/2:ℝ)*((z j:ℝ)*rate (n j))) l atTop := by
  have logGrow : Tendsto (fun j => Real.log (n j:ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  apply tendsto_atTop_mono' l _ (logGrow.const_mul_atTop hk)
  filter_upwards [grow.eventually_ge_atTop 1,lower] with j hn hz
  have one : (1:ℝ) ≤ n j := by exact_mod_cast hn
  have pos : (0:ℝ) < n j := by linarith
  have half : k*(n j:ℝ)^(1/2:ℝ) ≤ z j :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one
      (by linarith : (1/2:ℝ) ≤ 1/2+δ)) hk.le).trans hz
  have square : (n j:ℝ)^(1/2:ℝ)*(n j:ℝ)^(1/2:ℝ) = n j := by
    rw [←Real.rpow_add pos, show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  calc
    k*Real.log (n j:ℝ) = k*((n j:ℝ)^(1/2:ℝ)*(n j:ℝ)^(1/2:ℝ))*rate (n j) := by
      rw [square,rate]; field_simp
    _ = (n j:ℝ)^(1/2:ℝ)*((k*(n j:ℝ)^(1/2:ℝ))*rate (n j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right half (rate_mem _).1)
      (Real.rpow_nonneg pos.le _)

theorem along_window {S : Type*} {l : Filter S} (n z : S → ℕ) (q : S → ℝ) (grow : Tendsto n l atTop)
    {C : ℕ} (hC : 0 < C) {k K δlo δhi : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδlo : 0 ≤ δlo) (hδhi : δhi < 1/10)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (activation : ∀ j, rate (n j) = unionRate (C^2) (q j))
    (lower : ∀ᶠ j in l, k*(n j:ℝ)^(1/2+δlo:ℝ) ≤ z j)
    (upper : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δhi:ℝ)) :
    let p := fun j => rate (n j)
    let u := fun j => unionRate (z j) (p j)
    let v := fun j => unionRate (z j) (q j)
    Tendsto (fun j => q j / p j) l (𝓝 (1/(C:ℝ)^2)) ∧
    Tendsto (fun j => v j / u j) l (𝓝 (1/(C:ℝ)^2)) ∧
    Tendsto (fun j => (q j / p j) / (v j / u j)) l (𝓝 1) ∧
    Tendsto (fun j => (n j:ℝ)^(3/2:ℝ) / (u j*(n j:ℝ)^2)) l (𝓝 0) ∧
    Tendsto (fun j => (n j:ℝ) / (u j*(n j:ℝ)^2)) l (𝓝 0) := by
  dsimp only
  let p := fun j => rate (n j)
  let u := fun j => unionRate (z j) (p j)
  let v := fun j => unionRate (z j) (q j)
  let c : ℝ := 1/(C:ℝ)^2
  have cp : 0 < c := by dsimp [c]; positivity
  have bp : 0 < C^2 := pow_pos hC _
  have sratio : Tendsto (fun j => q j / p j) l (𝓝 c) := by
    simpa only [p,c,Nat.cast_pow] using single_ratio n q grow bp hq hq1 activation
  have pq (j) : q j ≤ p j := (single_le_union _ bp (hq j) (hq1 j)).trans_eq (activation j).symm
  have sp : Tendsto (fun j => (z j:ℝ)*p j) l (𝓝 0) :=
    sum_rate_tendsto_zero n z grow hK (by linarith : δhi<1/2) upper
  have sq : Tendsto (fun j => (z j:ℝ)*q j) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (Nat.cast_nonneg _) (hq j))
      (Eventually.of_forall fun j => mul_le_mul_of_nonneg_left (pq j) (Nat.cast_nonneg _)) sp
  have pos : ∀ᶠ j in l, 0 < (n j:ℝ) ∧ 0 < (z j:ℝ) ∧ 0 < p j ∧ 0 < q j := by
    filter_upwards [grow.eventually_ge_atTop 2,lower] with j hn hz
    have one : (1:ℝ) < n j := by exact_mod_cast hn
    have np : (0:ℝ) < n j := by linarith
    have zp := (mul_pos hk (Real.rpow_pos_of_pos np _)).trans_le hz
    have pp : 0 < p j := div_pos (Real.log_pos one) np
    refine ⟨np,zp,pp,?_⟩
    by_contra! nonpos
    have zero := le_antisymm nonpos (hq j)
    have bad : p j = 0 := by simpa [p,unionRate,zero] using activation j
    exact pp.ne' bad
  have den := SteinerUnionRate.ratio_limit z p (Eventually.of_forall fun j => rate_mem (n j))
    (pos.mono fun j h => mul_pos h.2.1 h.2.2.1) sp
  have num := SteinerUnionRate.ratio_limit z q (Eventually.of_forall fun j => ⟨hq j,hq1 j⟩)
    (pos.mono fun j h => mul_pos h.2.1 h.2.2.2) sq
  have uratio : Tendsto (fun j => v j / u j) l (𝓝 c) := by
    have combined := ((num.div den (by norm_num : (1:ℝ) ≠ 0)).mul sratio)
    apply (show Tendsto _ _ (𝓝 c) by simpa only [div_one,one_mul] using combined).congr'
    filter_upwards [pos] with j hj
    obtain ⟨_,zp,pp,qp⟩ := hj
    change ((v j/((z j:ℝ)*q j))/(u j/((z j:ℝ)*p j)))*(q j/p j) = v j/u j
    field_simp [zp.ne',pp.ne',qp.ne']
  have rel : Tendsto (fun j => (q j/p j)/(v j/u j)) l (𝓝 1) := by
    have h := sratio.div uratio cp.ne'
    rw [div_self cp.ne'] at h
    apply h.congr'
    exact Eventually.of_forall fun _ => rfl
  have shrink : ∀ᶠ j in l, (1/2:ℝ) ≤ u j / ((z j:ℝ)*p j) :=
    (den.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))).mono fun _ h => le_of_lt h
  have grow0 := scaled_sum_grows n z grow hk hδlo lower
  have growU : Tendsto (fun j => (n j:ℝ)^(1/2:ℝ)*u j) l atTop := by
    apply tendsto_atTop_mono' l _ (grow0.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    filter_upwards [pos,shrink] with j hj shrunk
    have base := (le_div_iff₀ (mul_pos hj.2.1 hj.2.2.1)).mp shrunk
    calc
      _ = (n j:ℝ)^(1/2:ℝ)*((1/2)*((z j:ℝ)*p j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left base (Real.rpow_nonneg hj.1.le _)
  have tiny : Tendsto (fun j => (n j:ℝ)^(3/2:ℝ)/(u j*(n j:ℝ)^2)) l (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp growU).congr'
    filter_upwards [pos] with j hj
    have zp : 0 < z j := by exact_mod_cast hj.2.1
    have up : 0 < u j := hj.2.2.1.trans_le (single_le_union _ zp (rate_mem _).1 (rate_mem _).2)
    have powers : (n j:ℝ)^(3/2:ℝ)*(n j:ℝ)^(1/2:ℝ) = (n j:ℝ)^2 := by
      rw [←Real.rpow_add hj.1,show (3/2:ℝ)+1/2=2 by norm_num]; norm_num
    change ((n j:ℝ)^(1/2:ℝ) * u j)⁻¹ = (n j:ℝ)^(3/2:ℝ)/(u j*(n j:ℝ)^2)
    rw [inv_eq_one_div, div_eq_div_iff (mul_pos (Real.rpow_pos_of_pos hj.1 _) up).ne'
      (mul_pos up (pow_pos hj.1 2)).ne']
    rw [one_mul,←powers]; ring
  refine ⟨sratio,uratio,rel,tiny,?_⟩
  apply squeeze_zero' _ _ tiny
  · filter_upwards [pos] with j hj
    have zp : 0 < z j := by exact_mod_cast hj.2.1
    have up : 0 ≤ u j := (rate_mem _).1.trans (single_le_union _ zp (rate_mem _).1 (rate_mem _).2)
    exact div_nonneg hj.1.le (mul_nonneg up (sq_nonneg _))
  · filter_upwards [grow.eventually_ge_atTop 1,pos] with j hn hj
    have zp : 0 < z j := by exact_mod_cast hj.2.1
    have up : 0 ≤ u j := (rate_mem _).1.trans (single_le_union _ zp (rate_mem _).1 (rate_mem _).2)
    apply div_le_div_of_nonneg_right _ (mul_nonneg up (sq_nonneg _))
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n j) (by norm_num : (1:ℝ) ≤ 3/2)

/-- The common-exponent specialization of the window bound. -/
theorem along {S : Type*} {l : Filter S} (n z : S → ℕ) (q : S → ℝ) (grow : Tendsto n l atTop)
    {C : ℕ} (hC : 0 < C) {k K δ : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ < 1/10)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (activation : ∀ j, rate (n j) = unionRate (C^2) (q j))
    (lower : ∀ᶠ j in l, k*(n j:ℝ)^(1/2+δ:ℝ) ≤ z j)
    (upper : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δ:ℝ)) :
    let p := fun j => rate (n j)
    let u := fun j => unionRate (z j) (p j)
    let v := fun j => unionRate (z j) (q j)
    Tendsto (fun j => q j / p j) l (𝓝 (1/(C:ℝ)^2)) ∧
    Tendsto (fun j => v j / u j) l (𝓝 (1/(C:ℝ)^2)) ∧
    Tendsto (fun j => (q j / p j) / (v j / u j)) l (𝓝 1) ∧
    Tendsto (fun j => (n j:ℝ)^(3/2:ℝ) / (u j*(n j:ℝ)^2)) l (𝓝 0) ∧
    Tendsto (fun j => (n j:ℝ) / (u j*(n j:ℝ)^2)) l (𝓝 0) :=
  along_window n z q grow hC hk hK hδ hδ1 hq hq1 activation lower upper

end SteinerConditionalRate
