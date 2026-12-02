import notes.Erdos559.SteinerRandomInheritance
import notes.Erdos559.SteinerInheritanceCanonicalParameters

/-!
The medium-cut and inheritance events hold with high probability at the
sparse host rate. Candidate size, cover size, and test size are all fixed
before the random graph is exposed.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerInheritanceIntegerParameters SteinerInheritanceCanonicalParameters
open SteinerMatchingRates SteinerInheritanceAsymptotic

namespace SteinerInheritanceAtScale

set_option maxHeartbeats 2400000 in
theorem eventually_failure {δ γ κ ξ η ε α K L : ℝ} {D : ℕ}
    (δ0 : 0 < δ) (δ1 : δ < 1/2) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (κ0 : 0 < κ)
    (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) (ε0 : 0 < ε) (α0 : 0 < α)
    (εα : ε ≤ α) (εaccurate : ε ≤ (η/32)/4)
    (Klarge : 24/(η/1024)^2 ≤ K) (Dlarge : 16/η^2 ≤ (D:ℝ))
    (Llarge : pairRate κ ξ+1 ≤ L) (L0 : 0 ≤ L)
    (εsmall : 2*ε ≤ (Real.exp (-L-2*(1/κ))/16)^D)
    (αsmall : 2*α ≤ (Real.exp (-L-2*(1/κ))/16)^D) :
    ∀ᶠ N : ℕ in atTop,
      let p := probability δ N
      let q := candidates κ N p
      let r := trialSize N p
      let m := cellSize ξ N
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
        (fun A => ¬SteinerRandomInheritance.Good A r q m γ ε η p) ≤
          1/(N:ℝ)^3 + 2*Real.exp (-(N:ℝ)) := by
  have intEst := eventually_parameters (kappa := κ) (K := K) (eta := η)
    (alpha := α) (beta := γ) (D := (D:ℝ)) δ0 κ0 (K_large η0 η1 Klarge)
    η0 η1 α0 γ0 Dlarge
  have canon := eventually_canonical (gamma := γ) (xi := ξ) δ0 δ1 κ0 γ0 ξ0 η0 Klarge
  have tail := eventually_total_failure (δ := δ) (γ := γ) (κ := κ) (ξ := ξ) (L := L)
    (by linarith only [δ0] : 0 < δ+1/2) γ0 κ0 ξ0 Llarge
  filter_upwards [canon, intEst, tail] with N can ints failure
  let p := probability δ N
  let q := candidates κ N p
  let B := edgeBudget N p
  let m := cellSize ξ N
  let s := witnessSize K N p
  let r := trialSize N p
  let h := threshold η q
  let ρ := Real.exp (-L*(q:ℝ))
  obtain ⟨N2,pLower,p0,p1,qLower,qUpper,bLower,bUpper,mLower,_,_,rBudget,
    testSize,testDegree⟩ := can
  have whole : γ*(N:ℝ) ≤ N := by
    simpa using mul_le_mul_of_nonneg_right γ1 (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  obtain ⟨_,r0,rs,rh,_,hq,gap,large,_,entropy⟩ :=
    ints (p := p) (q := q) (m := N) pLower p1 qLower whole
  have qD : q ≤ D*(h+1) := by exact_mod_cast large
  have room : (h:ℝ) ≤ η*q := by
    have low : (h:ℝ) ≤ η^2*(q:ℝ)/16 := Nat.floor_le (by positivity)
    have eta : η^2/16 ≤ η := by
      have square := mul_le_mul_of_nonneg_left η1 η0.le
      nlinarith only [square,η0]
    exact low.trans (by
      have improved := mul_le_mul_of_nonneg_right eta (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
      linarith only [improved])
  have scale : (N:ℝ)*p ≤ (q:ℝ)*(1/κ) := by
    rw [mul_one_div]
    exact (le_div_iff₀ κ0).mpr (by simpa [mul_assoc,mul_left_comm,mul_comm] using qLower)
  have tol : 0 ≤ L+2*(1/κ) := by positivity
  have bound := SteinerRandomInheritance.failure_mass (V := Fin N) r q m B
    p0.le p1 γ0.le (Real.exp_pos _).le
    (by simpa using N2) r0
    (by simpa using rBudget)
    (by simpa [mul_assoc,mul_left_comm,mul_comm] using bLower)
    (ε := ε) (η := η)
    (by
      intro X Y apart sizeX sizeY F reg upper
      have xn : X.card ≤ N := by simpa using card_le_univ X
      have yn : Y.card ≤ N := by simpa using card_le_univ Y
      have xLarge : γ*(N:ℝ) ≤ X.card := by simpa using sizeX
      have yLarge : γ*(N:ℝ) ≤ Y.card := by simpa using sizeY
      have qx : q ≤ X.card := by exact_mod_cast qUpper.trans xLarge
      have qy : q ≤ Y.card := by exact_mod_cast qUpper.trans yLarge
      have fits := (ints (p := p) (q := q) (m := Y.card) pLower p1 qLower yLarge).2.2.2.2.2.2.2.2.1
      have zEq : (η/32)/32 = η/1024 := by ring
      exact SteinerInheritanceWeightedCut.weighted_bad_pairs _ X Y N2 xn yn qx qy
        r0 rs rh hq qD p0.le η0 η1 ε0 α0 εα tol εsmall αsmall εaccurate room
        gap fits entropy (by simpa [zEq] using testSize) (by simpa [zEq] using testDegree)
        scale apart reg upper)
  have scalar := failure (budget := B) (m := m) (q := (q:ℝ)) (ρ := ρ)
    (Real.exp_pos _).le (by simpa [mul_assoc] using qLower) mLower bUpper le_rfl
  have decEq :
      (fun a b : Fin N => Classical.propDecidable (a=b)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  rw [decEq] at bound
  exact (by simpa [p,q,r,m,B,ρ] using bound : _ ≤ _).trans (add_le_add le_rfl scalar)

end SteinerInheritanceAtScale
