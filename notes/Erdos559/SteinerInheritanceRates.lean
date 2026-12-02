import notes.Erdos559.SteinerSubsetEntropy

/-!
Numerical bounds for the witness-compression proof of neighbourhood inheritance.
The normalized bad fraction can be made exponentially small in the sample
size. The final estimate absorbs the number of possible samples and the
probability that a fixed sample lies in the prescribed neighbourhoods.
-/

open Finset

namespace SteinerInheritanceRates

theorem power_of_fraction {q t D : ℕ} {x y : ℝ} (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (enough : q ≤ D*t) (small : x ≤ y^D) :
    x^t ≤ y^q := by
  calc
    x^t ≤ (y^D)^t := pow_le_pow_left₀ x0 small t
    _ = y^(D*t) := (pow_mul _ _ _).symm
    _ ≤ y^q := pow_le_pow_of_le_one y0 y1 enough

theorem bad_fraction {q t D : ℕ} {w η θ β : ℝ}
    (q1 : 1 ≤ q) (large : q ≤ D*t) (wcap : w ≤ (2:ℝ)^q)
    (η0 : 0 ≤ η) (θ0 : 0 ≤ θ) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (ηsmall : η ≤ (β/16)^D) (θsmall : θ ≤ (β/16)^D) :
    w*(q.choose t : ℝ)*η^t + (2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t ≤ β^q := by
  have cap : (q.choose t : ℝ) ≤ (2:ℝ)^q := by exact_mod_cast Nat.choose_le_two_pow q t
  have y0 : 0 ≤ β/16 := by positivity
  have y1 : β/16 ≤ 1 := by linarith
  have hη := power_of_fraction η0 y0 y1 large ηsmall
  have hθ := power_of_fraction θ0 y0 y1 large θsmall
  have left : w*(q.choose t : ℝ)*η^t ≤ (β/4)^q := by
    calc
      _ ≤ ((2:ℝ)^q*(2:ℝ)^q)*(β/16)^q :=
        mul_le_mul (mul_le_mul wcap cap (by positivity) (by positivity)) hη
          (by positivity) (by positivity)
      _ = _ := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
  have right : (2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t ≤ 2*(β/4)^q := by
    have comp := mul_le_mul (mul_le_mul_of_nonneg_left cap
      (show 0 ≤ (2:ℝ)^(q+1) by positivity)) hθ (by positivity) (by positivity)
    refine comp.trans_eq ?_
    rw [pow_succ]
    calc
      _ = 2*(((2:ℝ)^q*(2:ℝ)^q)*(β/16)^q) := by ring
      _ = _ := by
        rw [← mul_pow, ← mul_pow]
        congr 2
        ring
  have four : (4:ℝ) ≤ 4^q := by
    simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) q1)
  have last : 4*(β/4)^q ≤ β^q := by
    calc
      _ ≤ 4^q*(β/4)^q := mul_le_mul_of_nonneg_right four (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  linarith only [left,right,last,show 0 ≤ (β/4)^q by positivity]

theorem weighted_choose (N q : ℕ) {p : ℝ} (p0 : 0 ≤ p) (qN : q ≤ N) :
    (N.choose q : ℝ)*p^q ≤ Real.exp ((N:ℝ)*p) := by
  calc
    (N.choose q : ℝ)*p^q = p^q * 1^(N-q) * (N.choose q : ℝ) := by simp [mul_comm]
    _ ≤ ∑ j ∈ range (N+1), p^j * 1^(N-j) * (N.choose j : ℝ) :=
      single_le_sum (f := fun j : ℕ => p^j * (1:ℝ)^(N-j) * (N.choose j : ℝ))
        (fun j _ => by positivity) (a := q) (mem_range.mpr (by omega))
    _ = (p+1)^N := (add_pow p 1 N).symm
    _ ≤ Real.exp p ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) N
    _ = _ := (Real.exp_nat_mul p N).symm

theorem weighted_bad_count (Nx Ny q : ℕ) {p a β b : ℝ}
    (p0 : 0 ≤ p) (β0 : 0 ≤ β)
    (qX : q ≤ Nx) (qY : q ≤ Ny)
    (X : (Nx:ℝ)*p ≤ (q:ℝ)*a) (Y : (Ny:ℝ)*p ≤ (q:ℝ)*a)
    (small : b ≤ (Nx.choose q : ℝ)*(Ny.choose q : ℝ)*β^q) :
    b*p^(q+q) ≤ (Real.exp (a+a)*β)^q := by
  have hX : (Nx.choose q : ℝ)*p^q ≤ Real.exp a ^ q :=
    ((weighted_choose Nx q p0 qX).trans (Real.exp_le_exp.mpr X)).trans_eq (Real.exp_nat_mul a q)
  have hY : (Ny.choose q : ℝ)*p^q ≤ Real.exp a ^ q :=
    ((weighted_choose Ny q p0 qY).trans (Real.exp_le_exp.mpr Y)).trans_eq (Real.exp_nat_mul a q)
  calc
    b*p^(q+q) ≤ ((Nx.choose q : ℝ)*(Ny.choose q : ℝ)*β^q)*p^(q+q) :=
      mul_le_mul_of_nonneg_right small (by positivity)
    _ = ((Nx.choose q : ℝ)*p^q)*((Ny.choose q : ℝ)*p^q)*β^q := by rw [pow_add]; ring
    _ ≤ (Real.exp a ^ q)*(Real.exp a ^ q)*β^q :=
      mul_le_mul_of_nonneg_right (mul_le_mul hX hY (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow, ← Real.exp_add]

end SteinerInheritanceRates
