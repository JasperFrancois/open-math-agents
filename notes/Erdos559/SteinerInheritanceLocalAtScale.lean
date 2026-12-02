import notes.Erdos559.SteinerEqualCutInheritance
import notes.Erdos559.SteinerInheritanceWindowParameters

/-!
Inheritance at the sparse host rate for all equal-sized cuts. The
regularity tolerance can be fixed before the lower bound on cell sizes.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerInheritanceIntegerParameters SteinerInheritanceCanonicalParameters
open SteinerMatchingRates SteinerInheritanceLocalTail

namespace SteinerInheritanceLocalAtScale

set_option maxHeartbeats 3000000 in
theorem eventually_failure_on_window {δlo δhi γ κ ξ η ε α K L : ℝ} {D : ℕ}
    (δ0 : 0 < δlo) (δ1 : δhi < 1/2) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) (ε0 : 0 < ε) (α0 : 0 < α)
    (εα : ε ≤ α) (εaccurate : ε ≤ (η/32)/4)
    (Klarge : 24/(η/1024)^2 ≤ K) (Dlarge : 16/η^2 ≤ (D:ℝ))
    (Llarge : 1+(3*Real.log 2+1)/(ξ*κ) ≤ L) (L0 : 0 ≤ L)
    (εsmall : 2*ε ≤ (Real.exp (-L-2*(1/κ))/16)^D)
    (αsmall : 2*α ≤ (Real.exp (-L-2*(1/κ))/16)^D) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δlo N ≤ p → p ≤ probability δhi N →
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
        (fun A => ¬SteinerEqualCutInheritance.Good A (trialSize N p)
          (fun M => candidates κ M p) (cellSize ξ) γ ε η p) ≤
          1/(N:ℝ)^3 + 2*Real.exp (-(N:ℝ)) := by
  have intEst := SteinerInheritanceIntegerParameters.eventually_parameters
    (kappa := κ*γ) (K := K) (eta := η) (alpha := α) (beta := γ) (D := (D:ℝ))
    δ0 (mul_pos κ0 γ0) (K_large η0 η1 Klarge) η0 η1 α0 γ0 Dlarge
  have window := SteinerInheritanceWindowParameters.eventually_parameters δ0 δ1 γ0 κ0 ξ0 Llarge
  filter_upwards [intEst,window] with N ints window
  intro p lo hi
  obtain ⟨p0,p1,sizes⟩ := window.2 p lo hi
  let r := trialSize N p
  let s := witnessSize K N p
  let q (M : ℕ) := candidates κ M p
  let m := cellSize ξ
  let B (M : ℕ) := edgeBudget M p
  let ρ (M : ℕ) := Real.exp (-L*(q M:ℝ))
  let b := 2*Real.exp (-((Real.log 4+1)*(N:ℝ)))
  have N2 : 2 ≤ N := window.1
  have pLower : (N:ℝ)^(-(1/2)+δlo) ≤ p := by
    simpa [probability,sub_eq_add_neg,add_comm] using lo
  have trial := trial_log N p0
  have log0 := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  obtain ⟨testSize,testDegree⟩ := sampling_logs N p0 p1 log0 η0 Klarge
  have r1 : 1 ≤ r := by
    by_contra! h
    have zero : r = 0 := by omega
    change 42*Real.log N ≤ p*(r:ℝ) at trial
    rw [zero] at trial
    have logPos := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
    simp only [Nat.cast_zero, mul_zero] at trial
    linarith only [trial,logPos]
  have zEq : (η/32)/32 = η/1024 := by ring
  have tol : 0 ≤ L+2*(1/κ) := by positivity
  have estimate := SteinerEqualCutInheritance.failure_mass (V := Fin N) r q m B ρ
    p0.le p1 (show 0 ≤ b by positivity) (by simpa using N2) r1
    (by simpa using trial)
    (γ := γ) (ε := ε) (η := η)
    (num := by
      intro M mLarge
      have mLarge' : γ*(N:ℝ) ≤ M := by simpa using mLarge
      obtain ⟨_,_,_,blo,tail⟩ := sizes M mLarge'
      refine ⟨(Real.exp_pos _).le,?_,?_⟩
      · simpa [mul_assoc,mul_left_comm,mul_comm] using blo
      · simpa [B,ρ,m,b,q] using tail)
    (small := by
      intro X Y chosen F reg upper
      obtain ⟨apart,same,large⟩ := chosen
      let M := X.card
      let h := threshold η (q M)
      have mLarge : γ*(N:ℝ) ≤ M := by simpa using large
      obtain ⟨M2,qlo,qcap,_,_⟩ := sizes M mLarge
      have mN : M ≤ N := by simpa [M] using card_le_univ X
      have yN : γ*(N:ℝ) ≤ Y.card := by simpa [M,same] using mLarge
      have qy : q M ≤ Y.card := by simpa [M,same] using qcap
      have global : (κ*γ)*(N:ℝ)*p ≤ q M := by
        calc
          _ = κ*(γ*(N:ℝ))*p := by ring
          _ ≤ κ*(M:ℝ)*p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mLarge κ0.le) p0.le
          _ ≤ _ := qlo
      obtain ⟨_,_,rs,rh,_,hq,gap,largeD,fit,entropy⟩ :=
        ints (p := p) (q := q M) (m := Y.card) pLower p1 global yN
      have qD : q M ≤ D*(h+1) := by exact_mod_cast largeD
      have room : (h:ℝ) ≤ η*q M := by
        have floor : (h:ℝ) ≤ η^2*(q M:ℝ)/16 := Nat.floor_le (by positivity)
        have square := mul_le_mul_of_nonneg_left η1 η0.le
        have eta : η^2/16 ≤ η := by nlinarith only [square,η0]
        exact floor.trans (by
          have improved := mul_le_mul_of_nonneg_right eta (Nat.cast_nonneg (q M) : 0 ≤ (q M:ℝ))
          linarith only [improved])
      have sample : (M:ℝ)*p ≤ (q M:ℝ)*(1/κ) := by
        rw [mul_one_div]
        exact (le_div_iff₀ κ0).mpr (by simpa [mul_assoc,mul_left_comm,mul_comm] using qlo)
      have logLe : Real.log M ≤ Real.log N := Real.log_le_log
        (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast mN)
      have entropyM : 4*(s:ℝ)*Real.log M ≤ (q M:ℝ)*Real.log 2 :=
        (mul_le_mul_of_nonneg_left logLe (by positivity)).trans entropy
      have logs : 4*Real.log M ≤ 4*Real.log N := mul_le_mul_of_nonneg_left logLe (by norm_num)
      have yM : Y.card ≤ M := by simp [M,same]
      exact SteinerInheritanceWeightedCut.weighted_bad_pairs _ X Y M2 le_rfl yM qcap qy
        r1 rs rh hq qD p0.le η0 η1 ε0 α0 εα tol εsmall αsmall εaccurate room
        gap fit entropyM (logs.trans (by simpa [zEq] using testSize))
        (logs.trans (by simpa [zEq] using testDegree)) sample apart reg upper)
  have decEq :
      (fun a b : Fin N => Classical.propDecidable (a=b)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  rw [decEq] at estimate
  have factor : (4:ℝ)^N*b = 2*Real.exp (-(N:ℝ)) := by
    have four : (4:ℝ)^N = Real.exp ((N:ℝ)*Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    dsimp [b]
    rw [four]
    calc
      _ = 2*(Real.exp ((N:ℝ)*Real.log 4)*Real.exp (-((Real.log 4+1)*(N:ℝ)))) := by ring
      _ = _ := by
        rw [← Real.exp_add, show (N:ℝ)*Real.log 4 + -((Real.log 4+1)*(N:ℝ)) = -(N:ℝ) by ring]
  exact (by simpa [r,q,m] using estimate : _ ≤ 1/(N:ℝ)^3+(4:ℝ)^N*b).trans
    (by rw [factor])

theorem exists_tolerance_on_window {δlo δhi κ ξ η : ℝ}
    (δ0 : 0 < δlo) (δ1 : δhi < 1/2) (κ0 : 0 < κ) (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {γ : ℝ}, 0 < γ → ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δlo N ≤ p → p ≤ probability δhi N →
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
        (fun A => ¬SteinerEqualCutInheritance.Good A (trialSize N p)
          (fun M => candidates κ M p) (cellSize ξ) γ ε η p) ≤
          1/(N:ℝ)^3 + 2*Real.exp (-(N:ℝ)) := by
  let L := 1+(3*Real.log 2+1)/(ξ*κ)
  let K := 24/(η/1024)^2
  let D := ⌈16/η^2⌉₊
  let t := (Real.exp (-L-2*(1/κ))/16)^D
  let α := t/4
  let ε := min (α/2) ((η/32)/4)
  have t0 : 0 < t := by positivity
  have α0 : 0 < α := by positivity
  have ε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have εα : ε ≤ α := (min_le_left _ _).trans (by linarith only [α0])
  have εaccurate : ε ≤ (η/32)/4 := min_le_right _ _
  have smallα : 2*α ≤ t := by dsimp [α]; linarith only [t0]
  have smallε : 2*ε ≤ t := (mul_le_mul_of_nonneg_left εα (by norm_num)).trans smallα
  have L0 : 0 ≤ L := by
    dsimp [L]
    have log0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  refine ⟨ε,ε0,?_⟩
  intro γ γ0
  exact eventually_failure_on_window δ0 δ1 γ0 κ0 ξ0 η0 η1 ε0 α0 εα εaccurate
    (show 24/(η/1024)^2 ≤ K by rfl)
    (show 16/η^2 ≤ (D:ℝ) from Nat.le_ceil _)
    (show 1+(3*Real.log 2+1)/(ξ*κ) ≤ L by rfl) L0 smallε smallα

theorem eventually_failure {δ γ κ ξ η ε α K L : ℝ} {D : ℕ}
    (δ0 : 0 < δ) (δ1 : δ < 1/2) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) (ε0 : 0 < ε) (α0 : 0 < α)
    (εα : ε ≤ α) (εaccurate : ε ≤ (η/32)/4)
    (Klarge : 24/(η/1024)^2 ≤ K) (Dlarge : 16/η^2 ≤ (D:ℝ))
    (Llarge : 1+(3*Real.log 2+1)/(ξ*κ) ≤ L) (L0 : 0 ≤ L)
    (εsmall : 2*ε ≤ (Real.exp (-L-2*(1/κ))/16)^D)
    (αsmall : 2*α ≤ (Real.exp (-L-2*(1/κ))/16)^D) :
    ∀ᶠ N : ℕ in atTop,
      let p := probability δ N
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
        (fun A => ¬SteinerEqualCutInheritance.Good A (trialSize N p)
          (fun M => candidates κ M p) (cellSize ξ) γ ε η p) ≤
          1/(N:ℝ)^3 + 2*Real.exp (-(N:ℝ)) := by
  have bound := eventually_failure_on_window (δlo := δ) (δhi := δ)
    δ0 δ1 γ0 κ0 ξ0 η0 η1 ε0 α0 εα εaccurate Klarge Dlarge Llarge L0 εsmall αsmall
  filter_upwards [bound] with N h
  exact h (probability δ N) le_rfl le_rfl

theorem exists_tolerance {δ κ ξ η : ℝ}
    (δ0 : 0 < δ) (δ1 : δ < 1/2) (κ0 : 0 < κ) (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {γ : ℝ}, 0 < γ → ∀ᶠ N : ℕ in atTop,
      let p := probability δ N
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
        (fun A => ¬SteinerEqualCutInheritance.Good A (trialSize N p)
          (fun M => candidates κ M p) (cellSize ξ) γ ε η p) ≤
          1/(N:ℝ)^3 + 2*Real.exp (-(N:ℝ)) := by
  obtain ⟨ε,ε0,h⟩ := exists_tolerance_on_window (δlo := δ) (δhi := δ)
    δ0 δ1 κ0 ξ0 η0 η1
  refine ⟨ε,ε0,?_⟩
  intro γ γ0
  filter_upwards [h γ0] with N good
  exact good (probability δ N) le_rfl le_rfl

end SteinerInheritanceLocalAtScale
