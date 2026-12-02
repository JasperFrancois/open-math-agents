import notes.Erdos559.SteinerTaggedCountBounds
import notes.Erdos559.SteinerTaggedLayerSelection

/-!
The deletion argument uses a fixed positive fraction of the available
matchings. With exact activation log N / N, the sparse union rate still
lies between the two prescribed powers.
-/

open Filter Topology
open SteinerDegreeConcentration SteinerMatchingRates SteinerLayerUniformRates
open SteinerTaggedRateWindow SteinerTaggedRateCalibration SteinerUnionRate

namespace SteinerDeletionLayerRate

noncomputable def layerCount (C : ℕ) (δ : ℝ) (N : ℕ) : ℕ :=
  ⌊expectedDegree C δ N/2⌋₊

theorem replication_upper (N C : ℕ) (C2 : 2 ≤ C) :
    (replication N C:ℝ)*(C:ℝ) ≤ 2*(N:ℝ) := by
  let r := replication N C
  have divBound : r*(C-1) ≤ N := by
    exact (Nat.div_mul_le_self (N-1) (C-1)).trans (Nat.sub_le _ _)
  have product : (r:ℝ)*((C:ℝ)-1) ≤ N := by
    have cast : ((r*(C-1):ℕ):ℝ) ≤ N := by exact_mod_cast divBound
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ C by omega),Nat.cast_one] using cast
  have c2 : (2:ℝ) ≤ C := by exact_mod_cast C2
  have bound : (r:ℝ)*(C:ℝ) ≤ (r:ℝ)*(2*((C:ℝ)-1)) :=
    mul_le_mul_of_nonneg_left (by linarith only [c2]) (Nat.cast_nonneg r)
  calc
    _ ≤ _ := bound
    _ = 2*((r:ℝ)*((C:ℝ)-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left product (by norm_num)

theorem eventually_count_bounds {C : ℕ} (C2 : 2 ≤ C) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      let z := layerCount C δ N
      expectedDegree C δ N/3 ≤ (z:ℝ) ∧ (z:ℝ) ≤ expectedDegree C δ N/2 ∧
        (N:ℝ)^(1/2+δ:ℝ)/(6*(C:ℝ)) ≤ z ∧
        (z:ℝ) ≤ (N:ℝ)^(1/2+δ:ℝ) ∧
        (z:ℝ) ≤ 2*(N:ℝ)*probability δ N/(C:ℝ) := by
  have growth := degree_tendsto C2 (by linarith only [δ0] : 0 < δ+1/2)
  filter_upwards [growth.eventually_ge_atTop (6:ℝ),eventually_ge_atTop C] with N high large
  let t := expectedDegree C δ N
  let z := layerCount C δ N
  have t0 : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 6).trans high
  have floor : t/2 < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have low : t/3 ≤ (z:ℝ) := by
    change 6 ≤ t at high
    linarith only [floor,high]
  have upper : (z:ℝ) ≤ t/2 := Nat.floor_le (by positivity)
  have C0 : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  have powLower : (N:ℝ)^(1/2+δ:ℝ) ≤ (2*(C:ℝ))*t := by
    simpa [t,add_comm] using power_le_scaled C2 large δ
  have lowerBound : (N:ℝ)^(1/2+δ:ℝ)/(6*(C:ℝ)) ≤ (z:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 6*(C:ℝ))).mpr
    have scaled := mul_le_mul_of_nonneg_left low (show 0 ≤ 6*(C:ℝ) by positivity)
    nlinarith only [scaled,powLower]
  have rcap : (replication N C:ℝ) ≤ N := by
    exact_mod_cast (show replication N C ≤ N from
      (Nat.div_le_self (N-1) (C-1)).trans (Nat.sub_le _ _))
  have p0 : 0 ≤ probability δ N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have pN : (N:ℝ)*probability δ N = (N:ℝ)^(1/2+δ:ℝ) := by
    simpa [add_comm] using SteinerInheritanceLocalTail.scaled_probability (delta := δ)
      (show 0 < N by omega)
  have tBound : t ≤ (N:ℝ)^(1/2+δ:ℝ) := by
    calc
      _ ≤ probability δ N*(N:ℝ) := mul_le_mul_of_nonneg_left rcap p0
      _ = _ := by rw [mul_comm,pN]
  have edge : (z:ℝ) ≤ 2*(N:ℝ)*probability δ N/(C:ℝ) := by
    apply (le_div_iff₀ C0).mpr
    have first := mul_le_mul_of_nonneg_right upper C0.le
    have second := mul_le_mul_of_nonneg_left (replication_upper N C C2) p0
    dsimp [t,expectedDegree] at first
    nlinarith only [first,second,mul_nonneg (by positivity : (0:ℝ) ≤ N) p0]
  exact ⟨low,upper,lowerBound,(upper.trans (by linarith only [t0,tBound])),edge⟩

theorem eventually_matching_fit {C : ℕ} (C2 : 2 ≤ C) {δ η : ℝ}
    (δ0 : 0 < δ) (ηHalf : η ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop,
      let z := layerCount C δ N
      (z:ℝ) ≤ (1-η)*expectedDegree C δ N ∧
        (z:ℝ) ≤ 2*(N:ℝ)*probability δ N/(C:ℝ) := by
  filter_upwards [eventually_count_bounds C2 δ0] with N bounds
  have t0 : 0 ≤ expectedDegree C δ N := by unfold expectedDegree probability; positivity
  have half : (1:ℝ)/2 ≤ 1-η := by linarith only [ηHalf]
  refine ⟨bounds.2.1.trans ?_,bounds.2.2.2.2⟩
  simpa only [div_eq_mul_inv,one_mul,mul_comm (expectedDegree C δ N)] using
    mul_le_mul_of_nonneg_right half t0

private theorem union_count_mono {u v : ℕ} {q : ℝ}
    (count : u ≤ v) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    unionRate u q ≤ unionRate v q := by
  unfold unionRate
  exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr q1) (by linarith only [q0]) count) _

theorem eventually_sparse_rate_window {C : ℕ} (C2 : 2 ≤ C) {δlo δ δhi : ℝ}
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2) :
    ∀ᶠ N : ℕ in atTop,
      let z := layerCount C δ N
      let q := tagRate (C^2) (rate N)
      probability δlo N ≤ unionRate z q ∧ unionRate z q ≤ probability δhi N := by
  have δ0 := δlo0.trans lowerMargin
  have C0 : 0 < C := by omega
  have b0 : 0 < C^2 := pow_pos C0 _
  let e := (δ+δhi)/2
  have de : δ < e := by dsimp [e]; linarith only [upperMargin]
  have eh : e < δhi := by dsimp [e]; linarith only [upperMargin]
  have first := eventually_rate_window b0 δlo0 lowerMargin upperMargin δhiHalf
  have last := eventually_rate_window b0 δlo0 (lowerMargin.trans de) eh δhiHalf
  have big := SteinerTaggedCountBounds.eventually_count_bounds b0 δ0.le de
  have small := SteinerTaggedLayerSelection.eventually_count_fits (δ := δ) (η := 2/3) C2
    (by linarith only [δ0]) (by norm_num)
  filter_upwards [first,last,big,small,eventually_count_bounds C2 δ0] with N low high scale cap bounds
  let z := layerCount C δ N
  let q := tagRate (C^2) (rate N)
  have qmem : q ∈ Set.Icc (0:ℝ) 1 := SteinerTaggedCountBounds.tag_rate_mem _ _
  have firstCount : tagCount (C^2) (probability δ N) (rate N) ≤ z := by
    exact_mod_cast (show (tagCount (C^2) (probability δ N) (rate N):ℝ) ≤ z from
      (cap.trans (by nlinarith only [bounds.1])))
  have lastCount : z ≤ tagCount (C^2) (probability e N) (rate N) := by
    exact_mod_cast (bounds.2.2.2.1.trans scale.1)
  exact ⟨low.1.trans (union_count_mono firstCount qmem.1 qmem.2),
    (union_count_mono lastCount qmem.1 qmem.2).trans high.2⟩

end SteinerDeletionLayerRate
