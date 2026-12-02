import Mathlib

/-!
# Linear scales for monochromatic tree blow-ups in one matching layer

The jointness threshold and the tree order are small fixed fractions of
the ambient order. This chooses natural-number cut and part thresholds and
checks the simultaneous size inequalities used in Lemma 6.4.
-/

open Filter
open scoped Topology

namespace SteinerLayerMonoScale

theorem parameters (D k C : ℕ) (hC : 0<C) {γ : ℝ} (hγ : 0<γ) :
    ∃ α:ℝ, 0<α ∧ ∃ β:ℝ, 0<β ∧ ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ β*N →
      let s := ⌈α*N⌉₊
      let m := 2^(2*k)*((2*(D+2)+2)*s)
      α*N ≤ (s:ℝ) ∧ 2*(n-1)+1 ≤ s ∧ 2^(2*k)*s ≤ m ∧
        4*(C:ℝ)*(2*(20*n*D^2*(2*k+1))) ≤ γ*N ∧
        4*(C:ℝ)*(2*(5*D^2*(2*k+1)*m)) ≤ γ*N := by
  let P : ℝ := 2*(20*(D:ℝ)^2*(2*k+1))
  let Q : ℝ := 2*(5*(D:ℝ)^2*(2*k+1)*((2:ℝ)^(2*k)*(2*(D+2)+2)))
  let den : ℝ := 8*C*(1+P+Q)
  let a := γ/den
  let b := a/4
  have P0 : 0≤P := by dsimp [P]; positivity
  have Q0 : 0≤Q := by dsimp [Q]; positivity
  have denp : 0<den := by dsimp [den]; positivity
  have ap : 0<a := div_pos hγ denp
  have bp : 0<b := by dsimp [b]; positivity
  have balance : den*a=γ := by dsimp only [a]; field_simp
  refine ⟨a,ap,b,bp,?_⟩
  have sizes : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [sizes.eventually_ge_atTop (2/a)] with N large
  intro n small
  dsimp only
  let s := ⌈a*N⌉₊
  let m := 2^(2*k)*((2*(D+2)+2)*s)
  have lower : (2:ℝ) ≤ a*N := by
    have := (div_le_iff₀ ap).mp large
    simpa only [mul_comm] using this
  have ceilLower : a*N ≤ (s:ℝ) := Nat.le_ceil _
  have ceilUpper : (s:ℝ) ≤ 2*a*N := by
    have upper := Nat.ceil_lt_add_one (show 0≤a*(N:ℝ) by positivity)
    dsimp only [s]
    linarith
  have nUpper : (n:ℝ) ≤ 2*a*N := by
    dsimp only [b] at small
    linarith only [small,lower]
  have trees : 2*(n-1)+1 ≤ s := by
    have h : (2:ℝ)*n+1 ≤ s := by dsimp only [b] at small; linarith
    have hn : 2*n+1 ≤ s := by exact_mod_cast h
    omega
  have jointRoom : 2^(2*k)*s ≤ m := by
    dsimp only [m]
    apply Nat.mul_le_mul_left
    exact (by omega : 1≤2*(D+2)+2) |> fun h => by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right s h
  have bigP : 4*C*P*(n:ℝ) ≤ γ*N := calc
    _ ≤ 4*C*P*(2*a*N) := mul_le_mul_of_nonneg_left nUpper (by positivity)
    _ = (8*C*P)*a*N := by ring
    _ ≤ den*a*N := by
      gcongr
      dsimp only [den]
      gcongr
      linarith only [Q0]
    _ = _ := by rw [balance]
  have bigQ : 4*C*Q*(s:ℝ) ≤ γ*N := calc
    _ ≤ 4*C*Q*(2*a*N) := mul_le_mul_of_nonneg_left ceilUpper (by positivity)
    _ = (8*C*Q)*a*N := by ring
    _ ≤ den*a*N := by
      gcongr
      dsimp only [den]
      gcongr
      linarith only [P0]
    _ = _ := by rw [balance]
  refine ⟨ceilLower,trees,jointRoom,?_,?_⟩
  · convert bigP using 1
    dsimp only [P]
    ring
  · convert bigQ using 1
    dsimp only [Q,m]
    push_cast
    ring

end SteinerLayerMonoScale
