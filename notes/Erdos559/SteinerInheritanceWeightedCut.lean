import notes.Erdos559.SteinerInheritanceTestParameters
import notes.Erdos559.SteinerMediumCutUniformity

/-!
The weighted number of irregular samples is exponentially small. The
hypotheses refer only to the exposed cut, so that its exterior Bernoulli
edges can subsequently be treated independently.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerInheritanceWeightedCut

variable {V : Type*}

def upperCuts (G : SimpleGraph V) (X Y : Finset V) (r : ℕ) (p : ℝ) : Prop :=
  ∀ U W : Finset V, (U ⊆ X ∧ W ⊆ Y ∨ U ⊆ Y ∧ W ⊆ X) →
    r ≤ U.card → r ≤ W.card → ((G.interedges U W).card : ℝ) ≤ 2*p*U.card*W.card

theorem upper_of_sample {D : Finset (Sym2 V)} {p : ℝ} {r : ℕ}
    (good : SteinerMediumCutUniformity.Good p r D) (G : SimpleGraph V)
    (sub : G ≤ fromEdgeSet (D : Set (Sym2 V))) (X Y : Finset V) (apart : Disjoint X Y) :
    upperCuts G X Y r p := by
  intro U W included uSize wSize
  have disj : Disjoint U W := included.elim
    (fun h => Disjoint.mono h.1 h.2 apart)
    (fun h => Disjoint.mono h.1 h.2 apart.symm)
  have incl := SteinerArmExpansionEvent.interedges_le sub U W
  have cast : ((G.interedges U W).card : ℝ) ≤
      (((fromEdgeSet (D : Set (Sym2 V))).interedges U W).card : ℝ) := by exact_mod_cast incl
  simpa only [mul_assoc] using cast.trans (good U W disj uSize wSize)

theorem density_le_of_upper (G : SimpleGraph V) (X Y : Finset V) {r : ℕ} {p : ℝ}
    (r1 : 1 ≤ r) (rx : r ≤ X.card) (ry : r ≤ Y.card)
    (upper : upperCuts G X Y r p) :
    SparsePairs.density G X Y ≤ 2*p := by
  have xp : (0 : ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
  have yp : (0 : ℝ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) X Y,
    div_le_iff₀ (mul_pos xp yp)]
  simpa only [mul_assoc] using upper X Y (Or.inl ⟨le_rfl,le_rfl⟩) rx ry

set_option maxHeartbeats 1500000 in
theorem weighted_bad_pairs (G : SimpleGraph V) (X Y : Finset V) {N q s r h D : ℕ}
    (N2 : 2 ≤ N) (xN : X.card ≤ N) (yN : Y.card ≤ N)
    (qx : q ≤ X.card) (qy : q ≤ Y.card)
    (r1 : 1 ≤ r) (rs : 2*r ≤ s) (rh : r ≤ h) (hq : h+1 ≤ q) (large : q ≤ D*(h+1))
    {p η ε α L u : ℝ} (p0 : 0 ≤ p) (η0 : 0 < η) (η1 : η ≤ 1) (ε0 : 0 < ε)
    (α0 : 0 < α) (εα : ε ≤ α) (decay : 0 ≤ L+2*u)
    (εsmall : 2*ε ≤ (Real.exp (-L-2*u)/16)^D)
    (αsmall : 2*α ≤ (Real.exp (-L-2*u)/16)^D)
    (accuracy : ε ≤ (η/32)/4) (room : (h:ℝ) ≤ η*q)
    (gap : 2*p*h ≤ (η*p/8)*(η*q))
    (testFit : (s:ℝ) ≤ α*Y.card)
    (testCount : 4*(s:ℝ)*Real.log N ≤ (q:ℝ)*Real.log 2)
    (testSize : 4*Real.log N ≤ ((η/32)/32)^2*(s:ℝ)/6)
    (testDegrees : 4*Real.log N ≤ ((η/32)/32)^2*(3*(s:ℝ)*p)/6)
    (sampleScale : (N:ℝ)*p ≤ (q:ℝ)*u)
    (apart : Disjoint X Y) (reg : SparsePairs.Regular G ε p X Y)
    (upper : upperCuts G X Y r p) :
    ((SteinerInheritanceSmallSets.badPairs G X Y q η p (η*p/8)).card : ℝ) *
      p^(q+q) ≤ Real.exp (-L*(q:ℝ)) := by
  let β := Real.exp (-L-2*u)
  let a := η*p/8
  let γ := η/32
  let z := γ/32
  let g := γ/32
  let b := (γ+ε)*p
  obtain ⟨γ0,z0,z1,g0,g1,margin,slack,regularMargin⟩ :=
    SteinerInheritanceTestParameters.accuracy η0 η1 p0 accuracy
  have q1 : 1 ≤ q := by omega
  have s0 : 0 < s := by omega
  have rx : r ≤ X.card := by omega
  have ry : r ≤ Y.card := by omega
  have dcap := density_le_of_upper G X Y r1 rx ry upper
  have β0 : 0 ≤ β := (Real.exp_pos _).le
  have β1 : β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [decay])
  have ε1 : ε ≤ 1 := by linarith only [accuracy,η1]
  have budget := SteinerInheritanceTestParameters.failure_budget
    (show (2:ℝ) ≤ N by exact_mod_cast N2) (show (X.card:ℝ) ≤ N by exact_mod_cast xN)
    testSize testDegrees
  have normalized := SteinerInheritanceSmallSets.count_bad_pairs G X Y
    (SteinerInheritanceVertexTests.tests Y s r) qx qy q1 rh hq large
    ε0 η0 η1 α0 (show 0 ≤ a by positivity) β0 β1 εsmall αsmall εα slack regularMargin
    room gap reg apart dcap (SteinerInheritanceVertexTests.tests_card Y s r N q N2 yN testCount)
    (fun _ => SteinerInheritanceVertexTests.tests_range Y s r)
    upper (by
      intro W wy fit
      have ws : s ≤ W.card := by exact_mod_cast testFit.trans fit
      exact SteinerInheritanceVertexTests.test_exists G X Y W s r s0 r1 rs wy ws
        p0 ε1 dcap z0.le z1 g0.le g1 γ0.le margin (show (γ+ε)*p ≤ b by rfl) budget)
  have bound (T : Finset V) (tN : T.card ≤ N) : (T.card:ℝ)*p ≤ (q:ℝ)*u :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast tN) p0).trans sampleScale
  have weighted := SteinerInheritanceRates.weighted_bad_count X.card Y.card q p0 β0
    qx qy (bound X xN) (bound Y yN) normalized
  have expEq : Real.exp (u+u)*β = Real.exp (-L) := by
    dsimp [β]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [expEq, ← Real.exp_nat_mul] at weighted
  simpa only [mul_comm (q:ℝ)] using weighted

end SteinerInheritanceWeightedCut
