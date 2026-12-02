import notes.Erdos559.SteinerUpperUniform

/-!
# Upper tails from a bound on the total cut weight

The reserve-cell argument in Theorem 3.11 needs an upper-tail bound even
when the two sides of the cut intersect, or the allowed edge population
contains fewer edges than the cut's complete graph.
-/

open Finset FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerReserveTail

theorem upper_from_mean_bound {I : Type*} [DecidableEq I]
    (s : Finset I) (w : I → ℝ) {p M : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 ≤ M)
    (weights : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (bound : ∑ i ∈ s, w i ≤ M) :
    upperMass s p w (2*p*M) ≤ Real.exp (-(p*M)/6) := by
  let t := Real.log (1 + (1:ℝ)/2)
  have ht : 0 ≤ t := Real.log_nonneg (by norm_num)
  have et : Real.exp t = 1 + (1:ℝ)/2 := Real.exp_log (by norm_num)
  have gap : (1:ℝ)/6 ≤ 2*t-1/2 := by
    have h := RamseyWeightedChernoff.tilt_gap (g := 1) (by norm_num) le_rfl
    norm_num [t] at h ⊢
    exact h
  have pm : 0 ≤ p*M := mul_nonneg hp hM
  have untilted : (p*(Real.exp t-1))*(∑ i ∈ s,w i) ≤ (p/2)*M := by
    rw [et, show p * (1 + (1:ℝ)/2 - 1) = p/2 by ring]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  have tilt := mul_le_mul_of_nonneg_right gap pm
  calc
    _ ≤ Real.exp (-t*(2*p*M)) * ∏ i ∈ s, (p*Real.exp (t*w i)+(1-p)) :=
      upperMass_le s w _ hp hp1 ht
    _ ≤ Real.exp (-t*(2*p*M)) * Real.exp ((p*(Real.exp t-1))*∑ i ∈ s,w i) :=
      mul_le_mul_of_nonneg_left (RamseyWeightedChernoff.moment_bound s w hp hp1 weights t)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [untilted, tilt]

/-- A union bound where one side need only have order `1/p` vertices.
The other side is linear in the ambient order. Intersections are allowed. -/
theorem all_cuts {I V : Type*} [DecidableEq I] [Fintype V] (s : Finset I)
    (bad : Finset V → Finset V → Finset I → Prop)
    {p K α : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hα : 0 ≤ α)
    (budget : 6*(Real.log 4 + 1) ≤ K*α)
    (single : ∀ U W, eventMass s p (bad U W) ≤
      Real.exp (-(p*(U.card:ℝ)*(W.card:ℝ))/6)) :
    eventMass s p (fun A => ∃ U W : Finset V, K ≤ p*(U.card:ℝ) ∧
      α*(Fintype.card V:ℝ) ≤ W.card ∧ bad U W A) ≤
      Real.exp (-(Fintype.card V:ℝ)) := by
  let n := Fintype.card V
  let Q : Finset (Finset V × Finset V) := Finset.univ.filter fun j =>
    K ≤ p*(j.1.card:ℝ) ∧ α*(n:ℝ) ≤ j.2.card
  let F : ℝ := Real.exp (-(K*α*n)/6)
  have reduce : eventMass s p (fun A => ∃ U W : Finset V, K ≤ p*(U.card:ℝ) ∧
      α*(n:ℝ) ≤ W.card ∧ bad U W A) ≤ eventMass s p (fun A =>
        ∃ j ∈ Q, bad j.1 j.2 A) := by
    apply event_mono s hp hp1
    rintro A _ ⟨U,W,hU,hW,fail⟩
    exact ⟨(U,W), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU,hW⟩, fail⟩
  have one (j) (hj : j ∈ Q) : eventMass s p (bad j.1 j.2) ≤ F := by
    obtain ⟨hu,hw⟩ := (Finset.mem_filter.mp hj).2
    have product := mul_le_mul hu hw (mul_nonneg hα (Nat.cast_nonneg n))
      (mul_nonneg hp (Nat.cast_nonneg j.1.card))
    refine (single _ _).trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [product]
  have count : Q.card ≤ 4^n := calc
    _ ≤ (Finset.univ : Finset (Finset V × Finset V)).card :=
      Finset.card_le_card (Finset.filter_subset ..)
    _ = _ := by simp [Fintype.card_prod, Fintype.card_finset, n, ← mul_pow]
  have expo : (4:ℝ)^n * F ≤ Real.exp (-(n:ℝ)) := by
    have pow : (4:ℝ)^n = Real.exp ((n:ℝ)*Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    rw [pow, show F = Real.exp (-(K*α*n)/6) from rfl, ← Real.exp_add, Real.exp_le_exp]
    have big := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) n)
    linarith only [big]
  calc
    _ ≤ _ := reduce
    _ ≤ ∑ j ∈ Q, eventMass s p (bad j.1 j.2) := FiniteBernoulli.union_bound s hp hp1 Q _
    _ ≤ ∑ _j ∈ Q, F := Finset.sum_le_sum one
    _ = (Q.card:ℝ)*F := by simp
    _ ≤ (4:ℝ)^n*F := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_pos _).le
    _ ≤ _ := expo

end SteinerReserveTail
