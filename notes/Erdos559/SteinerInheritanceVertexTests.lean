import notes.Erdos559.SteinerInheritanceSmallSets
import notes.Erdos559.SteinerInheritanceTestFamily
import notes.Erdos559.SteinerVertexSample

/-! Supply the smaller test sets required by the finite inheritance count. -/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerInheritanceVertexTests

variable {V : Type*}

local notation "links" => SteinerRegularTrimming.links

noncomputable def tests (Y : Finset V) (s r : ℕ) : Finset (Finset V) :=
  (SteinerInheritanceTestFamily.tests Y s).filter fun T => r ≤ T.card

theorem tests_range (Y : Finset V) (s r : ℕ) {T : Finset V}
    (mem : T ∈ tests Y s r) : T ⊆ Y ∧ r ≤ T.card :=
  ⟨(SteinerInheritanceTestFamily.mem_tests.mp (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩

theorem tests_card (Y : Finset V) (s r N q : ℕ) (N2 : 2 ≤ N) (yn : Y.card ≤ N)
    (room : 4*(s:ℝ)*Real.log N ≤ (q:ℝ)*Real.log 2) :
    (tests Y s r).card ≤ 2^q :=
  (card_filter_le _ _).trans (SteinerInheritanceTestFamily.card_tests_le_two_pow Y s N q N2 yn room)

set_option maxHeartbeats 850000 in
theorem test_exists (G : SimpleGraph V) (X Y W : Finset V) (s r : ℕ)
    (s0 : 0 < s) (r0 : 0 < r) (rFit : 2*r ≤ s) (wy : W ⊆ Y) (fit : s ≤ W.card)
    {p ε g z γ b : ℝ} (p0 : 0 ≤ p) (e1 : ε ≤ 1)
    (dCap : SparsePairs.density G X Y ≤ 2*p)
    (z0 : 0 ≤ z) (z1 : z ≤ 1/2) (g0 : 0 ≤ g) (g1 : g ≤ 1) (γ0 : 0 ≤ γ)
    (margin : g*3+ε+z*3 ≤ γ*(1-z)) (deviation : (γ+ε)*p ≤ b)
    (budget : 2*Real.exp (-(z^2*(s:ℝ))/6) +
      (X.card : ℝ)*(2*Real.exp (-(g^2*(3*(s:ℝ)*p))/6)) < 1) :
    ∃ T ∈ tests Y s r, T ⊆ W ∧ T.Nonempty ∧ ∀ x ∈ X,
      |((links G x W).card : ℝ)/W.card - SparsePairs.density G X Y| ≤ ε*p →
      |((links G x T).card : ℝ)/T.card - ((links G x W).card : ℝ)/W.card| ≤ b := by
  let d := SparsePairs.density G X Y
  let hot := X.filter fun x => |((links G x W).card : ℝ)/W.card - d| ≤ ε*p
  have hw : W.Nonempty := card_pos.mp (s0.trans_le fit)
  have d0 : 0 ≤ d := by unfold d SparsePairs.density; positivity
  have d3 : d ≤ 3*p := dCap.trans (by linarith only [p0])
  have hotCap (x : V) (hx : x ∈ hot) :
      |((links G x W).card : ℝ)/W.card - d| ≤ ε*p ∧
        ((links G x W).card : ℝ)/W.card ≤ 3*p := by
    have e := (mem_filter.mp hx).2
    have upper := (le_abs_self _).trans e
    have ep := mul_le_mul_of_nonneg_right e1 p0
    exact ⟨e,by linarith only [upper,ep,dCap]⟩
  have hcard : (hot.card : ℝ) ≤ X.card := by exact_mod_cast card_filter_le X _
  have hotBudget : 2*Real.exp (-(z^2*(s:ℝ))/6) +
      (hot.card : ℝ)*(2*Real.exp (-(g^2*(3*(s:ℝ)*p))/6)) < 1 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_lt budget
  obtain ⟨T,tw,_,lower,upper,keep⟩ := SteinerVertexSample.sample_degrees
    G W hot hw (by exact_mod_cast s0 : 0 < (s:ℝ)) (by exact_mod_cast fit)
    p0 d0 (by norm_num : (0:ℝ) ≤ 3) d3 z0 z1 g0 g1 γ0 hotCap margin hotBudget
  have low : r ≤ T.card := by
    have sr : (r:ℝ) ≤ (s:ℝ)/2 := by
      have cast : 2*(r:ℝ) ≤ (s:ℝ) := by exact_mod_cast rFit
      linarith only [cast]
    exact_mod_cast sr.trans lower
  have up : T.card ≤ 2*s := by exact_mod_cast upper
  refine ⟨T,mem_filter.mpr ⟨SteinerInheritanceTestFamily.mem_tests.mpr ⟨tw.trans wy,up⟩,low⟩,
    tw,card_pos.mp (r0.trans_le low),?_⟩
  intro x hx near
  have after := keep x (mem_filter.mpr ⟨hx,near⟩)
  have central := abs_sub_le (((links G x T).card : ℝ)/T.card) d
    (((links G x W).card : ℝ)/W.card)
  rw [abs_sub_comm d] at central
  linarith only [central,near,after,deviation]

end SteinerInheritanceVertexTests
