import notes.Erdos559.SteinerWidthBudget

/-!
The branch-dependent banks may have different capacities. One positive
target fraction fits all of them, and a single reserve constant suffices
for that target fraction.
-/

open Finset
open scoped Classical
open SteinerPreparedCellNumeric

namespace SteinerSharedWidthBudget

theorem exists_common_target {I : Type*} [Fintype I] [Nonempty I]
    (l k : ℕ) (theta kappa gamma : I → ℝ) {cap : ℝ}
    (theta0 : ∀ i, 0 < theta i) (kappa0 : ∀ i, 0 < kappa i) (gamma0 : ∀ i, 0 < gamma i)
    (cap0 : 0 < cap) :
    ∃ (nu c : I → ℝ) (mu K : ℝ), 0 < mu ∧ mu ≤ cap ∧
      0 < K ∧ 6*(Real.log 4+1) ≤ K*(mu/2) ∧
      ∀ i, 0 < nu i ∧ nu i ≤ theta i*(sliceProportion l/2)*kappa i*gamma i/4 ∧
        0 < bankDelta (nu i) k ∧ bankDelta (nu i) k ≤ 1 ∧
        0 < c i ∧ c i ≤ 1 ∧
        c i ≤ bankDelta (nu i) k*(bankEta (nu i) k-2*bankDelta (nu i) k)/64 ∧
        mu ≤ theta i*gamma i/128 ∧ mu ≤ (3/32:ℝ)*gamma i ∧ mu ≤ c i/2 := by
  have branch (i : I) := SteinerWidthBudget.exists_late_constants l k
    (theta0 i) (kappa0 i) (gamma0 i) cap0
  choose nu c width reserve h using branch
  obtain ⟨i₀,_,minimum⟩ :=
    Finset.exists_min_image (Finset.univ : Finset I) width Finset.univ_nonempty
  let mu := width i₀
  have lower (i : I) : mu ≤ width i := minimum i (mem_univ i)
  obtain ⟨_,_,_,_,_,_,_,mu0,_,_,_,muCap,_,_⟩ := h i₀
  have log0 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  let K := 12*(Real.log 4+1)/mu
  have K0 : 0 < K := by
    have muPos : 0 < mu := mu0
    dsimp [K]
    positivity
  have reserveRoom : 6*(Real.log 4+1) ≤ K*(mu/2) := by
    have muPos : 0 < mu := mu0
    have equality : K*(mu/2) = 6*(Real.log 4+1) := by
      dsimp only [K]
      field_simp [muPos.ne'] <;> ring
    exact equality.ge
  refine ⟨nu,c,mu,K,mu0,muCap,K0,reserveRoom,?_⟩
  intro i
  obtain ⟨nu0,nuCap,slack0,slack1,c0,c1,cCap,_,cut,target,bank,_,_,_⟩ := h i
  exact ⟨nu0,nuCap,slack0,slack1,c0,c1,cCap,
    (lower i).trans cut,(lower i).trans target,(lower i).trans bank⟩

end SteinerSharedWidthBudget
