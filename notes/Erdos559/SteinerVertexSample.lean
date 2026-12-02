import notes.Erdos559.SteinerDegreeConcentration
import notes.Erdos559.SteinerRegularTrimming

/-!
# Bernoulli vertex witnesses

Sample each vertex independently. Additive exponential bounds for
unit-bounded weights hold with a common upper bound on the mean. This
lets one control many neighborhood counts even when their expectations
differ, together with the random witness size.
-/

open Finset FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerVertexSample

variable {I : Type*} [DecidableEq I]

theorem additive_upper (s : Finset I) (w : I → ℝ) {p g M : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) (M0 : 0 ≤ M)
    (weights : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (capacity : p*(∑ i ∈ s,w i) ≤ M) :
    eventMass s p (fun A => p*(∑ i ∈ s,w i)+g*M ≤ ∑ i ∈ A,w i) ≤
      Real.exp (-(g^2*M)/6) := by
  let t := Real.log (1+g/2)
  let W := ∑ i ∈ s,w i
  have t0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have expt : Real.exp t = 1+g/2 := Real.exp_log (by linarith)
  have step : t ≤ g/2 := by
    have := Real.log_le_sub_one_of_pos (show 0<(1+g/2 : ℝ) by linarith)
    change Real.log (1+g/2) ≤ _
    linarith
  have replace := mul_le_mul_of_nonneg_left capacity (sub_nonneg.mpr step)
  have gap := mul_le_mul_of_nonneg_right (RamseyWeightedChernoff.tilt_gap g0 g1) M0
  rw [event_upperMass]
  calc
    _ ≤ Real.exp (-t*(p*W+g*M)) * ∏ i ∈ s, (p*Real.exp (t*w i)+(1-p)) :=
      upperMass_le s w _ p0 p1 t0
    _ ≤ Real.exp (-t*(p*W+g*M)) * Real.exp ((p*(Real.exp t-1))*W) :=
      mul_le_mul_of_nonneg_left (RamseyWeightedChernoff.moment_bound s w p0 p1 weights t)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add,Real.exp_le_exp,expt]
      change (g/2-t)*(p*W) ≤ (g/2-t)*M at replace
      nlinarith only [replace,gap]

theorem additive_lower (s : Finset I) (w : I → ℝ) {p g M : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) (M0 : 0 ≤ M)
    (weights : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (capacity : p*(∑ i ∈ s,w i) ≤ M) :
    eventMass s p (fun A => (∑ i ∈ A,w i) ≤ p*(∑ i ∈ s,w i)-g*M) ≤
      Real.exp (-(g^2*M)/4) := by
  let t := Real.log (1-g/2)
  let W := ∑ i ∈ s,w i
  let a := p*W-g*M
  have t0 : t ≤ 0 := Real.log_nonpos (by linarith : 0≤1-g/2) (by linarith)
  have expt : Real.exp t = 1-g/2 := Real.exp_log (by linarith)
  have step : t ≤ -(g/2) := by
    have := Real.log_le_sub_one_of_pos (show 0<(1-g/2 : ℝ) by linarith)
    change Real.log (1-g/2) ≤ _
    linarith
  have replace := mul_le_mul_of_nonneg_left capacity
    (show 0 ≤ -t-g/2 by linarith only [step])
  have gap := mul_le_mul_of_nonneg_right (RamseyWeightedChernoff.lower_tilt_gap g0 g1) M0
  have same : eventMass s p (fun A => (∑ i ∈ A,w i) ≤ p*(∑ i ∈ s,w i)-g*M) =
      upperMass s p (fun i => -w i) (-a) := by
    rw [←event_upperMass]
    apply congrArg (eventMass s p)
    funext A
    apply propext
    simp only [Finset.sum_neg_distrib,neg_le_neg_iff,a,W]
  rw [same]
  calc
    _ ≤ Real.exp (t*(-a))*∏ i ∈ s, (p*Real.exp (t*w i)+(1-p)) := by
      simpa only [neg_neg,neg_mul_neg] using
        upperMass_le s (fun i => -w i) (-a) p0 p1 (neg_nonneg.mpr t0)
    _ ≤ Real.exp (t*(-a))*Real.exp ((p*(Real.exp t-1))*W) :=
      mul_le_mul_of_nonneg_left (RamseyWeightedChernoff.moment_bound s w p0 p1 weights t)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add,Real.exp_le_exp,expt]
      dsimp only [a]
      change (-t-g/2)*(p*W) ≤ (-t-g/2)*M at replace
      nlinarith only [replace,gap]

/-- Two-sided additive concentration with a common upper mean. -/
theorem additive_tail (s : Finset I) (w : I → ℝ) {p g M : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) (M0 : 0 ≤ M)
    (weights : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (capacity : p*(∑ i ∈ s,w i) ≤ M) :
    eventMass s p (fun A => g*M < |(∑ i ∈ A,w i)-p*(∑ i ∈ s,w i)|) ≤
      2*Real.exp (-(g^2*M)/6) := by
  let upper := fun A : Finset I => p*(∑ i ∈ s,w i)+g*M ≤ ∑ i ∈ A,w i
  let lower := fun A : Finset I => (∑ i ∈ A,w i) ≤ p*(∑ i ∈ s,w i)-g*M
  have projection :
      eventMass s p (fun A => g*M < |(∑ i ∈ A,w i)-p*(∑ i ∈ s,w i)|) ≤
        eventMass s p (fun A => upper A ∨ lower A) := by
    apply event_mono s p0 p1
    intro A _ bad
    by_cases nonneg : 0 ≤ (∑ i ∈ A,w i)-p*(∑ i ∈ s,w i)
    · rw [abs_of_nonneg nonneg] at bad
      left
      dsimp [upper]
      linarith only [bad]
    · rw [abs_of_neg (lt_of_not_ge nonneg)] at bad
      right
      dsimp [lower]
      linarith only [bad]
  have low := additive_lower s w p0 p1 g0 g1 M0 weights capacity
  have high := additive_upper s w p0 p1 g0 g1 M0 weights capacity
  have compare : Real.exp (-(g^2*M)/4) ≤ Real.exp (-(g^2*M)/6) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg (sq_nonneg g) M0]
  calc
    _ ≤ _ := projection
    _ ≤ eventMass s p upper + eventMass s p lower := event_or_le s p0 p1 upper lower
    _ ≤ Real.exp (-(g^2*M)/6) + Real.exp (-(g^2*M)/6) :=
      add_le_add high (low.trans compare)
    _ = _ := by ring

/-- A prescribed additive deviation can exceed the upper mean. -/
theorem additive_prescribed (s : Finset I) (w : I → ℝ) {p M a : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (M0 : 0 ≤ M) (a0 : 0 ≤ a)
    (weights : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (capacity : p*(∑ i ∈ s,w i) ≤ M) :
    eventMass s p (fun A => a < |(∑ i ∈ A,w i)-p*(∑ i ∈ s,w i)|) ≤
      2*Real.exp (-(a^2)/(6*(M+a))) := by
  let B := M+a
  have B0 : 0 ≤ B := add_nonneg M0 a0
  by_cases positive : 0 < B
  · let g := a/B
    have g0 : 0 ≤ g := div_nonneg a0 positive.le
    have g1 : g ≤ 1 := (div_le_one positive).mpr (by dsimp [B]; linarith)
    have cap : p*(∑ i ∈ s,w i) ≤ B := capacity.trans (by dsimp [B]; linarith)
    have trace := additive_tail s w p0 p1 g0 g1 B0 weights cap
    have same : g*B = a := div_mul_cancel₀ _ positive.ne'
    rw [same] at trace
    refine trace.trans_eq ?_
    apply congrArg (fun t : ℝ => 2*Real.exp t)
    change -((a/B)^2*B)/6 = -(a^2)/(6*B)
    field_simp [positive.ne']
  · have zero : B = 0 := le_antisymm (le_of_not_gt positive) B0
    have cap := event_mono s p0 p1 (P := fun A => a < |(∑ i ∈ A,w i)-p*(∑ i ∈ s,w i)|)
      (Q := fun _ => True) (fun _ _ _ => trivial)
    have total : eventMass s p (fun _ => True) = 1 := by
      unfold eventMass
      simpa only [if_true] using mass_sum s p
    rw [total] at cap
    refine cap.trans ?_
    rw [show M+a = 0 from zero]
    norm_num

theorem count_tail (W : Finset I) {q g M : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) (M0 : 0 ≤ M)
    (cap : q*(W.card : ℝ) ≤ M) :
    eventMass W q (fun A => g*M < |(A.card : ℝ)-q*(W.card : ℝ)|) ≤
      2*Real.exp (-(g^2*M)/6) := by
  have h := additive_tail W (fun _ => (1 : ℝ)) q0 q1 g0 g1 M0
    (by intro i hi; norm_num) (by simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using cap)
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h

theorem intersection_tail (W T : Finset I) (sub : T ⊆ W) {q g M : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) (M0 : 0 ≤ M)
    (cap : q*(T.card : ℝ) ≤ M) :
    eventMass W q (fun A => g*M < |((A ∩ T).card : ℝ)-q*(T.card : ℝ)|) ≤
      2*Real.exp (-(g^2*M)/6) := by
  rw [BernoulliRestriction.restrict_event W T sub q
    (fun A => g*M < |(A.card : ℝ)-q*(T.card : ℝ)|)]
  exact count_tail T q0 q1 g0 g1 M0 cap

/-- Select one witness satisfying a size margin and all requested
intersection margins at once. -/
theorem simultaneous {J : Type*} (W : Finset I) (tests : Finset J) (target : J → Finset I)
    (sub : ∀ j ∈ tests, target j ⊆ W)
    {q s z g M : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (s0 : 0 ≤ s)
    (mean : q*(W.card : ℝ) = s) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (g0 : 0 ≤ g) (g1 : g ≤ 1) (M0 : 0 ≤ M)
    (cap : ∀ j ∈ tests, q*((target j).card : ℝ) ≤ M)
    (budget : 2*Real.exp (-(z^2*s)/6) +
      (tests.card : ℝ)*(2*Real.exp (-(g^2*M)/6)) < 1) :
    ∃ S ⊆ W, |(S.card : ℝ)-s| ≤ z*s ∧
      ∀ j ∈ tests, |((S ∩ target j).card : ℝ)-q*((target j).card : ℝ)| ≤ g*M := by
  let badSize := fun A : Finset I => z*s < |(A.card : ℝ)-s|
  let badTest := fun (j : J) (A : Finset I) =>
    g*M < |((A ∩ target j).card : ℝ)-q*((target j).card : ℝ)|
  have sizeBound : eventMass W q badSize ≤ 2*Real.exp (-(z^2*s)/6) := by
    simpa only [mean,badSize] using count_tail W q0 q1 z0 z1 s0 mean.le
  have testBound (j : J) (hj : j ∈ tests) :
      eventMass W q (badTest j) ≤ 2*Real.exp (-(g^2*M)/6) :=
    intersection_tail W (target j) (sub j hj) q0 q1 g0 g1 M0 (cap j hj)
  have failure : eventMass W q (fun A => badSize A ∨ ∃ j ∈ tests, badTest j A) < 1 := by
    refine (event_or_le W q0 q1 _ _).trans_lt ?_
    have each := (union_bound W q0 q1 tests badTest).trans (Finset.sum_le_sum testBound)
    have each' : eventMass W q (fun A => ∃ j ∈ tests,badTest j A) ≤
        (tests.card : ℝ)*(2*Real.exp (-(g^2*M)/6)) := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using each
    exact (add_le_add sizeBound each').trans_lt budget
  have exists_sample : ∃ A ∈ W.powerset, ¬ (badSize A ∨ ∃ j ∈ tests,badTest j A) := by
    by_contra absent
    have failed (A : Finset I) (hA : A ∈ W.powerset) :
        badSize A ∨ ∃ j ∈ tests,badTest j A := by
      by_contra h
      exact absent ⟨A,hA,h⟩
    have totalMass : eventMass W q (fun A => badSize A ∨ ∃ j ∈ tests,badTest j A) = 1 := by
      unfold eventMass
      calc
        _ = ∑ A ∈ W.powerset,mass W A q :=
          Finset.sum_congr rfl fun A hA => if_pos (failed A hA)
        _ = _ := mass_sum W q
    rw [totalMass] at failure
    exact (lt_irrefl _ failure)
  obtain ⟨S,hS,good⟩ := exists_sample
  exact ⟨S,Finset.mem_powerset.mp hS,le_of_not_gt (fun h => good (.inl h)),
    fun j hj => le_of_not_gt (fun h => good (.inr ⟨j,hj,h⟩))⟩

open SimpleGraph SteinerRegularTrimming in
theorem links_inter_sample (G : SimpleGraph I) (x : I) (S W : Finset I) (sub : S ⊆ W) :
    links G x S = S ∩ links G x W := by
  ext y
  simp only [links,Finset.mem_filter,Finset.mem_inter]
  exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

open SimpleGraph SteinerRegularTrimming in
set_option maxHeartbeats 850000 in
/-- Sample a vertex witness with stable degree densities around d. -/
theorem sample_degrees (G : SimpleGraph I) (W hot : Finset I) (nonempty : W.Nonempty)
    {s p d eps C z g gamma : ℝ} (s0 : 0 < s) (sW : s ≤ W.card)
    (p0 : 0 ≤ p) (d0 : 0 ≤ d) (C0 : 0 ≤ C) (dCap : d ≤ C*p)
    (z0 : 0 ≤ z) (z1 : z ≤ 1/2) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (gamma0 : 0 ≤ gamma)
    (typical : ∀ x ∈ hot,
      |((links G x W).card : ℝ)/(W.card : ℝ)-d| ≤ eps*p ∧
        ((links G x W).card : ℝ)/(W.card : ℝ) ≤ C*p)
    (margin : g*C + eps + z*C ≤ gamma*(1-z))
    (budget : 2*Real.exp (-(z^2*s)/6) +
      (hot.card : ℝ)*(2*Real.exp (-(g^2*(C*s*p))/6)) < 1) :
    ∃ W0 ⊆ W, |(W0.card : ℝ)-s| ≤ z*s ∧ s/2 ≤ (W0.card : ℝ) ∧ (W0.card : ℝ) ≤ 2*s ∧
      ∀ x ∈ hot, |((links G x W0).card : ℝ)/(W0.card : ℝ)-d| ≤ gamma*p := by
  let nw := (W.card : ℝ)
  let q := s/nw
  have nw0 : 0 < nw := by
    change (0 : ℝ) < W.card
    exact_mod_cast Finset.card_pos.mpr nonempty
  have q0 : 0 ≤ q := div_nonneg s0.le nw0.le
  have q1 : q ≤ 1 := (div_le_iff₀ nw0).mpr (by simpa using sW)
  have mean : q*(W.card : ℝ) = s := div_mul_cancel₀ _ nw0.ne'
  have scaled (x : I) :
      q*((links G x W).card : ℝ) = s*(((links G x W).card : ℝ)/nw) := by
    dsimp [q]
    ring
  have cap (x : I) (hx : x ∈ hot) : q*((links G x W).card : ℝ) ≤ C*s*p := by
    rw [scaled x]
    have h := mul_le_mul_of_nonneg_left (typical x hx).2 s0.le
    change s*(((links G x W).card : ℝ)/nw) ≤ s*(C*p) at h
    linarith only [h]
  obtain ⟨W0,sub,sized,withCount⟩ := simultaneous W hot (fun x => links G x W)
    (fun _ _ => Finset.filter_subset ..) q0 q1 s0.le mean z0 (by linarith) g0 g1
    (show 0 ≤ C*s*p by positivity) cap budget
  let m := (W0.card : ℝ)
  have sizeEstimate := abs_le.mp sized
  have lower : (1-z)*s ≤ m := by dsimp [m]; linarith only [sizeEstimate.1]
  have zSmall := mul_le_mul_of_nonneg_right z1 s0.le
  have half : s/2 ≤ m := by linarith only [lower,zSmall]
  have m0 : 0 < m := (half_pos s0).trans_le half
  have top : m ≤ 2*s := by dsimp [m]; linarith only [sizeEstimate.2,zSmall,s0]
  refine ⟨W0,sub,sized,half,top,fun x hx => ?_⟩
  let D := ((links G x W0).card : ℝ)
  let mu := q*((links G x W).card : ℝ)
  have counts := withCount x hx
  rw [←links_inter_sample G x W0 W sub] at counts
  change |D-mu| ≤ g*(C*s*p) at counts
  have centered : |mu-d*s| ≤ eps*p*s := by
    dsimp only [mu]
    rw [scaled x, show s*(((links G x W).card : ℝ)/nw)-d*s =
      s*(((links G x W).card : ℝ)/nw-d) by ring, abs_mul,abs_of_pos s0]
    have h := mul_le_mul_of_nonneg_left (typical x hx).1 s0.le
    linarith only [h]
  have sizeLoss : |d*(s-m)| ≤ C*p*(z*s) := by
    rw [abs_mul,abs_of_nonneg d0,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left sized d0).trans
      (mul_le_mul_of_nonneg_right dCap (mul_nonneg z0 s0.le))
  have discrepancy : |D-d*m| ≤ gamma*p*m := by
    calc
      _ = |(D-mu)+((mu-d*s)+d*(s-m))| := by congr 1; ring
      _ ≤ |D-mu|+(|mu-d*s|+|d*(s-m)|) :=
        (abs_add_le ..).trans (add_le_add le_rfl (abs_add_le ..))
      _ ≤ g*(C*s*p)+(eps*p*s+C*p*(z*s)) := add_le_add counts (add_le_add centered sizeLoss)
      _ = (g*C+eps+z*C)*(p*s) := by ring
      _ ≤ (gamma*(1-z))*(p*s) := mul_le_mul_of_nonneg_right margin (mul_nonneg p0 s0.le)
      _ = (gamma*p)*((1-z)*s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (mul_nonneg gamma0 p0)
  change |D/m-d| ≤ gamma*p
  rw [show D/m-d = (D-d*m)/m by rw [sub_div,mul_div_cancel_right₀ _ m0.ne'],
    abs_div,abs_of_pos m0]
  exact (div_le_iff₀ m0).mpr discrepancy

end SteinerVertexSample
