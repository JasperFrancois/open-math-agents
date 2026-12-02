import notes.Erdos559.SteinerAffineOrderScaling
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
A fixed positive target fraction on large affine orders gives the exact
all-target-orders cubic host bound in the Erdős 559 reduction.
-/

open Filter SimpleGraph
open scoped Classical Topology

namespace SteinerAffineCubicHosts

def CubicHostBound (ε : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Fintype.card V = k →
      H.IsRegularOfDegree 3 →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        (F.edgeSet.ncard : ℝ) ≤ (k:ℝ)^(3/2+ε:ℝ) ∧
        ∀ R : SimpleGraph (Fin m), R ≤ F → H.IsContained R ∨ H.IsContained (F \ R)

def OnAffineOrders (C : ℕ) (μ δ : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, (∃ d : ℕ, N = C^d) →
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V), (Fintype.card V:ℝ) ≤ μ*N →
      (∀ a, H.degree a ≤ 3) →
        ∃ F : SimpleGraph (Fin N),
          (F.edgeSet.ncard : ℝ) ≤ (N:ℝ)^(3/2+2*δ:ℝ) ∧
          ∀ R : SimpleGraph (Fin N), R ≤ F → H.IsContained R ∨ H.IsContained (F \ R)

theorem of_affine_orders {C : ℕ} (C2 : 2 ≤ C) {μ δ ε : ℝ}
    (μ0 : 0 < μ) (δ0 : 0 < δ) (gap : 2*δ < ε) (hosts : OnAffineOrders C μ δ) :
    CubicHostBound ε := by
  let L : ℕ := ⌈1/μ⌉₊
  let size (n : ℕ) := C^Nat.clog C (L*n)
  have L0 : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have μL : (1:ℝ) ≤ μ*(L:ℝ) := by
    have raised := (div_le_iff₀ μ0).mp (Nat.le_ceil (1/μ))
    simpa [L,mul_comm] using raised
  have grows : Tendsto size atTop atTop := SteinerAffineOrderScaling.tendsto_scaled_order C L C2 L0
  have scale := SteinerAffineOrderScaling.eventually_scaled_power C L C2 L0
    (show 0 ≤ 3/2+2*δ by positivity) (show 3/2+2*δ < 3/2+ε by linarith only [gap])
  change ∀ᶠ k : ℕ in atTop, _
  filter_upwards [grows.eventually hosts,scale] with k gives budget
  intro V _ H hk cubic
  have width : (k:ℝ) ≤ μ*size k := by
    have lower : (L:ℝ)*k ≤ (size k:ℝ) := by exact_mod_cast budget.1
    calc
      _ ≤ (μ*(L:ℝ))*(k:ℝ) := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right μL (Nat.cast_nonneg k)
      _ = μ*((L:ℝ)*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower μ0.le
  have degree : ∀ a, H.degree a ≤ 3 := fun a => (cubic a).le
  obtain ⟨F,edges,colours⟩ := gives ⟨Nat.clog C (L*k),rfl⟩ V H
    (by simpa only [hk] using width) degree
  exact ⟨size k,F,edges.trans budget.2,colours⟩

theorem cubic_hosts
    (family : ∀ δ : ℝ, 0 < δ → δ < 1/10 →
      ∃ (C : ℕ) (μ : ℝ), 2 ≤ C ∧ 0 < μ ∧ OnAffineOrders C μ δ) :
    ∀ ε : ℝ, 0 < ε → CubicHostBound ε := by
  intro ε ε0
  let δ : ℝ := min (ε/4) (1/20)
  have δ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have δ1 : δ < 1/10 := (min_le_right _ _).trans_lt (by norm_num)
  have gap : 2*δ < ε := by
    have small : δ ≤ ε/4 := min_le_left _ _
    linarith only [small,ε0]
  obtain ⟨C,μ,C2,μ0,hosts⟩ := family δ δ0 δ1
  exact of_affine_orders C2 μ0 δ0 gap hosts

end SteinerAffineCubicHosts
