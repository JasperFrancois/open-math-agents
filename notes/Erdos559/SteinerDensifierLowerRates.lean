import notes.Erdos559.SteinerLayerUniformRates

/-!
# Simultaneous lower-tail estimates after choosing a densifier

The last probabilistic step in the proof of Lemma 5.22 of Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048), requires a lower edge count that survives
the later choice of the densifier and vertex classes. Index the bad events by
the layer and the two disjoint sets of vertices supporting a cut. A bound for
each fixed eligible test gives a simultaneous bound over all such choices.

The number of tests is at most `z*4^n`. For `p=log(n)/n`, linear-sized
classes and at most linearly many layers, this prefactor times the fixed-test
tail is eventually at most `exp(-n)`. A sublinear polynomial layer bound also
suffices. The assumed fixed-test estimate and its graph interpretation are
separate from this counting and rate calculation.
-/

open Filter Real Finset FiniteBernoulli
open scoped BigOperators Classical Topology

namespace SteinerDensifierLowerRates

theorem union_lower_tail {I L V : Type*} [DecidableEq I] [Fintype V] (pool : Finset I)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (layers : Finset L)
    (eligible : L → Finset V → Finset V → Prop)
    (bad : L → Finset V → Finset V → Finset I → Prop) (p β : ℝ) (m C : ℕ)
    (per : ∀ i ∈ layers, ∀ U W : Finset V, Disjoint U W → eligible i U W →
      eventMass pool ρ (bad i U W) ≤ Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2))) :
    eventMass pool ρ (fun A => ∃ i ∈ layers, ∃ U W : Finset V,
      Disjoint U W ∧ eligible i U W ∧ bad i U W A) ≤
      (layers.card:ℝ)*(4:ℝ)^(Fintype.card V)*Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2)) := by
  classical
  let tests := (layers ×ˢ (Finset.univ : Finset (Finset V × Finset V))).filter
    (fun j => Disjoint j.2.1 j.2.2 ∧ eligible j.1 j.2.1 j.2.2)
  let failure := fun j : L × Finset V × Finset V => bad j.1 j.2.1 j.2.2
  let tail := Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2))
  have ins : eventMass pool ρ (fun A => ∃ i ∈ layers, ∃ U W : Finset V,
      Disjoint U W ∧ eligible i U W ∧ bad i U W A) ≤ eventMass pool ρ (fun A => ∃ j∈tests, failure j A) := by
    refine event_mono pool hρ hρ1 ?_
    rintro A _ ⟨i,hi,U,W,d,e,b⟩
    exact ⟨(i,U,W),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,d,e⟩,b⟩
  have one (j) (hj : j ∈ tests) : eventMass pool ρ (failure j) ≤ tail := by
    obtain ⟨poolMember,d,e⟩ := Finset.mem_filter.mp hj
    exact per j.1 (Finset.mem_product.mp poolMember).1 j.2.1 j.2.2 d e
  have allpairs : (Finset.univ : Finset (Finset V × Finset V)).card = 4^Fintype.card V := by
    simp [Fintype.card_prod, Fintype.card_finset, ←mul_pow]
  have count : tests.card ≤ layers.card * 4^(Fintype.card V) := calc
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset ..)
    _ = _ := by rw [Finset.card_product, allpairs]
  calc
    _ ≤ _ := ins
    _ ≤ _ := FiniteBernoulli.union_bound pool hρ hρ1 tests failure
    _ ≤ ∑ _j ∈ tests, tail := Finset.sum_le_sum one
    _ = (tests.card:ℝ)*tail := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_pos _).le

theorem finite_exp_bound (z n m C : ℕ) {p β : ℝ} (hC : 0 < C)
    (threshold : 128*(C:ℝ)^2*((n:ℝ)*(Real.log 4+1)+Real.log (z:ℝ)) ≤ p*β^2*(m:ℝ)^2) :
    (z:ℝ)*(4:ℝ)^n*Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2)) ≤ Real.exp (-(n:ℝ)) := by
  by_cases zero : z = 0
  · subst z; simpa only [Nat.cast_zero, zero_mul] using (Real.exp_pos (-(n:ℝ))).le
  have zp : (0:ℝ) < z := by exact_mod_cast Nat.pos_of_ne_zero zero
  have cp : (0:ℝ) < C := by exact_mod_cast hC
  have factor : (z:ℝ)*(4:ℝ)^n = Real.exp (Real.log z+(n:ℝ)*Real.log 4) := by
    rw [Real.exp_add,Real.exp_log zp,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<4)]
  have scale : (n:ℝ)*(Real.log 4+1)+Real.log (z:ℝ) ≤ p*β^2*(m:ℝ)^2/(128*(C:ℝ)^2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [threshold])
  rw [factor,←Real.exp_add,Real.exp_le_exp,neg_div]
  linarith only [scale]

private theorem nat_le_two_pow (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have unit : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    linarith

open SteinerLayerUniformRates

/-- Linear layer counts and linear-sized cells suffice at `p=log(n)/n`. -/
theorem eventual_failure_bound {S : Type*} {l : Filter S} (n z m : S → ℕ)
    (grow : Tendsto n l atTop) {C : ℕ} (hC : 0 < C) {β μ K : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (_hK : 0 ≤ K)
    (sizes : ∀ᶠ j in l, μ*(n j:ℝ) ≤ m j) (layers : ∀ᶠ j in l, (z j:ℝ) ≤ K*n j) :
    ∀ᶠ j in l, (z j:ℝ)*(4:ℝ)^(n j)*
      Real.exp (-(rate (n j)*β^2*(m j:ℝ)^2)/(128*(C:ℝ)^2)) ≤ Real.exp (-(n j:ℝ)) := by
  have reals : Tendsto (fun j => (n j : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp grow
  have logs : Tendsto (fun j => Real.log (n j:ℝ)) l atTop := Real.tendsto_log_atTop.comp reals
  have positive : 0 < β^2*μ^2 := by positivity
  filter_upwards [sizes,layers,reals.eventually_ge_atTop K,grow.eventually_ge_atTop 1,
    logs.eventually_ge_atTop (128*(C:ℝ)^2*(2*Real.log 4+1)/(β^2*μ^2))] with j large few kn hn enough
  by_cases empty : z j = 0
  · simpa only [empty, Nat.cast_zero, zero_mul] using (Real.exp_pos (-(n j:ℝ))).le
  have zp : 0 < (z j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero empty
  have np : 0 < (n j:ℝ) := by exact_mod_cast hn
  have count : (z j:ℝ) ≤ (4:ℝ)^(n j) := by
    calc
      _ ≤ _ := few
      _ ≤ (n j:ℝ)*(n j:ℝ) := mul_le_mul_of_nonneg_right kn np.le
      _ ≤ (2:ℝ)^(n j)*2^(n j) := mul_le_mul (nat_le_two_pow _) (nat_le_two_pow _) np.le (by positivity)
      _ = _ := by rw [←mul_pow]; norm_num
  have log_z : Real.log (z j:ℝ) ≤ (n j:ℝ)*Real.log 4 := by
    have le := Real.log_le_log zp count
    rwa [Real.log_pow] at le
  apply finite_exp_bound _ _ _ _ hC
  have logBound := (div_le_iff₀ positive).mp enough
  calc
    _ ≤ 128*(C:ℝ)^2*((n j:ℝ)*(2*Real.log 4+1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [log_z]) (by positivity)
    _ = (128*(C:ℝ)^2*(2*Real.log 4+1))*(n j:ℝ) := by ring
    _ ≤ (Real.log (n j:ℝ)*(β^2*μ^2))*(n j:ℝ) := mul_le_mul_of_nonneg_right logBound np.le
    _ = rate (n j)*β^2*(μ*(n j:ℝ))^2 := by unfold rate; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hμ.le np.le) large 2)
      (mul_nonneg (rate_mem _).1 (sq_nonneg _))

/-- The sublinear polynomial layer count of the host construction implies the same bound. -/
theorem eventual_power_failure_bound {S : Type*} {l : Filter S} (n z m : S → ℕ)
    (grow : Tendsto n l atTop) {C : ℕ} (hC : 0 < C) {β μ K δ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hK : 0 ≤ K) (hδ : δ < 1/2)
    (sizes : ∀ᶠ j in l, μ*(n j:ℝ) ≤ m j)
    (layers : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δ:ℝ)) :
    ∀ᶠ j in l, (z j:ℝ)*(4:ℝ)^(n j)*
      Real.exp (-(rate (n j)*β^2*(m j:ℝ)^2)/(128*(C:ℝ)^2)) ≤ Real.exp (-(n j:ℝ)) := by
  apply eventual_failure_bound n z m grow hC hβ hμ hK sizes
  filter_upwards [grow.eventually_ge_atTop 1,layers] with j hn hz
  have one : (1:ℝ) ≤ n j := by exact_mod_cast hn
  apply hz.trans (mul_le_mul_of_nonneg_left _ hK)
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le one (by linarith : (1/2+δ:ℝ) ≤ 1))

end SteinerDensifierLowerRates
