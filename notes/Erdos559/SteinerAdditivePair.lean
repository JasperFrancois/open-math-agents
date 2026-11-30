import notes.Erdos559.SteinerSubcutTransfer

/-!
# Additive subcut transfer for one thinned red pair

For the thinning in Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three*, Lemma 5.10, this module controls the change in each
large subcut density in absolute units of `εq`. Here `q` is the marginal edge
probability of the thinned graph and `p` is the block activation probability.

If the original red pair is `(ε,p)`-regular with density at least `γp` and
`2ε ≤ γ`, then, under the finite threshold of `SteinerAdditivePair.regular_failure`,
the conditional failure mass of the transferred pair is at most `2 exp(-n)`.
Its successful outcome is `(4ε,q)`-regular and has density at least `γq/2`.
The original red density can be as large as one. See https://arxiv.org/abs/2207.05048.
-/

open Finset SimpleGraph SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning SparsePairs
open scoped Classical

namespace SparsePairs
theorem additive_transfer {V : Type*} (R F : SimpleGraph V) (X Y : Finset V)
    {ε p q γ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (gap : 2*ε ≤ γ) (reg : Regular R ε p X Y) (lower : γ*p ≤ density R X Y)
    (additive : ∀ U ⊆ X, ∀ W ⊆ Y, ε*(X.card:ℝ) ≤ U.card → ε*(Y.card:ℝ) ≤ W.card →
      |density F U W - (q/p)*density R U W| ≤ ε*q) :
    Regular F (4*ε) q X Y ∧ (γ/2)*q ≤ density F X Y := by
  let z := q/p
  have hz : 0 ≤ z := div_nonneg hq.le hp.le
  have scale : z*p = q := div_mul_cancel₀ _ hp.ne'
  have resc (x : ℝ) : z*(x*p) = x*q := calc
    _ = x*(z*p) := by ring
    _ = _ := by rw [scale]
  have full : |density F X Y - z*density R X Y| ≤ ε*q :=
    additive X Finset.Subset.rfl Y Finset.Subset.rfl
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg (α:=ℝ) X.card))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg (α:=ℝ) Y.card))
  constructor
  · refine ⟨reg.1, ?_⟩
    intro U xu W yw hu hw
    have le4 : ε ≤ 4*ε := by linarith
    have xbig := (mul_le_mul_of_nonneg_right le4 (Nat.cast_nonneg (α:=ℝ) X.card)).trans hu
    have ybig := (mul_le_mul_of_nonneg_right le4 (Nat.cast_nonneg (α:=ℝ) Y.card)).trans hw
    have sampled := additive U xu W yw xbig ybig
    have middle : |z*density R U W - z*density R X Y| ≤ ε*q := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hz, ← resc ε]
      exact mul_le_mul_of_nonneg_left (reg.2 U xu W yw xbig ybig) hz
    have triangle := abs_sub_le (density F U W) (z*density R U W) (density F X Y)
    have inner := abs_sub_le (z*density R U W) (z*density R X Y) (density F X Y)
    rw [abs_sub_comm (z*density R X Y) (density F X Y)] at inner
    calc
      _ ≤ |density F U W - z*density R U W| +
          (|z*density R U W - z*density R X Y| + |density F X Y - z*density R X Y|) :=
        triangle.trans (add_le_add le_rfl inner)
      _ ≤ ε*q + (ε*q + ε*q) := add_le_add sampled (add_le_add middle full)
      _ ≤ _ := by nlinarith only [mul_nonneg he.le hq.le]
  · have base := mul_le_mul_of_nonneg_left lower hz
    rw [resc] at base
    nlinarith only [base, (abs_le.mp full).1, mul_le_mul_of_nonneg_right gap hq.le]

/-- Every failure gives an actual parent subcut violating the additive tolerance. -/
theorem additive_transfer_failure {V : Type*} (R F : SimpleGraph V) (X Y : Finset V)
    {ε p q γ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (gap : 2*ε ≤ γ) (reg : Regular R ε p X Y) (lower : γ*p ≤ density R X Y)
    (bad : ¬ (Regular F (4*ε) q X Y ∧ (γ/2)*q ≤ density F X Y)) :
    ∃ U ⊆ X, ∃ W ⊆ Y, ε*(X.card:ℝ) ≤ U.card ∧ ε*(Y.card:ℝ) ≤ W.card ∧
      ε*q < |density F U W - (q/p)*density R U W| := by
  by_contra! allGood
  exact bad (additive_transfer R F X Y he he1 hp hq gap reg lower allGood)

end SparsePairs


namespace AdditiveRedCut

theorem density_le_one {V : Type*} (R : SimpleGraph V) (X Y : Finset V)
    (nx : 0 < X.card) (ny : 0 < Y.card) : density R X Y ≤ 1 := by
  have pos : (0:ℝ) < (X.card:ℝ)*Y.card :=
    mul_pos (by exact_mod_cast nx) (by exact_mod_cast ny)
  unfold density
  exact (div_le_one pos).mpr (by exact_mod_cast R.card_interedges_le_mul X Y)

/-- Conditional failure probability for a strict additive density error on the fixed pair. -/
theorem fixed_cut {I V : Type*} [Fintype V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (R : SimpleGraph V)
    (hR : R ≤ blockGraph B A) (X Y : Finset V) (disj : Disjoint X Y)
    (nx : 0 < X.card) (ny : 0 < Y.card) {C : ℕ} (hC : 2 ≤ C)
    (size : ∀ i∈A, (B i).card ≤ C) {p q ε : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (active : ∀ i∈A, activeProb (blockEdges B i) q=p)
    (he : 0 < ε) (lower : ε*p ≤ density R X Y) :
    conditionalBad B blocks A q (fun E =>
      ε*q < |density (R ⊓ fromEdgeSet (E : Set (Sym2 V))) X Y - (q/p)*density R X Y|) ≤
      2 * Real.exp (-(ε^2*p*q*(X.card:ℝ)*Y.card)/(6*(C.choose 2:ℝ))) := by
  let d := density R X Y
  let area : ℝ := (X.card:ℝ)*Y.card
  let e : ℝ := (R.interedges X Y).card
  let g := ε*p/d
  let μ := (q/p)*e
  have apos : 0 < area := mul_pos (by exact_mod_cast nx) (by exact_mod_cast ny)
  have dp : 0 < d := (mul_pos he hp).trans_le lower
  have unit : d ≤ 1 := density_le_one R X Y nx ny
  have gpos : 0 < g := div_pos (mul_pos he hp) dp
  have gone : g ≤ 1 := (div_le_one dp).mpr lower
  have ec : d*area = e := div_mul_cancel₀ _ apos.ne'
  have scale : g*(q/p)*d = ε*q := by dsimp [g]; field_simp
  have inc : conditionalBad B blocks A q (fun E =>
      ε*q < |density (R ⊓ fromEdgeSet (E : Set (Sym2 V))) X Y - (q/p)*density R X Y|) ≤
      conditionalBad B blocks A q (fun E => SteinerSubcutTransfer.CutFails R E X Y (q/p) g) := by
    apply SteinerSubcutTransfer.bad_mono B blocks A hq hq1 (fun i hi => (active i hi).symm ▸ hp)
    intro E bad
    by_contra outside
    have est := SteinerSubcutTransfer.density_control R E X Y (q/p) g outside
    change _ ≤ g*(q/p)*d at est
    rw [scale] at est
    exact (not_lt_of_ge est) bad
  have hμ : 0 ≤ μ := mul_nonneg (div_nonneg hq hp.le) (Nat.cast_nonneg _)
  have exponent : ε^2*p*q*(X.card:ℝ)*Y.card ≤ g^2*μ := calc
    _ = (g^2*μ)*d := by
      change ε^2*p*q*(X.card:ℝ)*Y.card = (g^2*((q/p)*e))*d
      rw [←ec]
      dsimp only [g,area]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hμ) unit
  have tail : conditionalBad B blocks A q (fun E => SteinerSubcutTransfer.CutFails R E X Y (q/p) g) ≤
      2*Real.exp (-(g^2*μ)/(6*(C.choose 2:ℝ))) :=
    RedCutStatistic.conditional_cut_count B blocks A design sub R hR X Y disj hC size hp hq hq1 active gpos gone
  have den : (0:ℝ) < 6*(C.choose 2:ℝ) := mul_pos (by norm_num) (by exact_mod_cast Nat.choose_pos hC)
  exact (inc.trans tail).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg exponent) den.le)) (by norm_num))

end AdditiveRedCut

namespace SteinerAdditivePair

open SteinerSubcutTransfer

/-- Finite one-parent transfer in additive density units. The hypotheses on the parent
are sparse regularity and a density lower bound; the threshold depends on the sizes of
the two vertex classes and the two sampling rates. -/
theorem regular_failure {I V : Type*} [Fintype V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (R : SimpleGraph V)
    (hR : R ≤ blockGraph B A) (X Y : Finset V) {C : ℕ} (hC : 2 ≤ C)
    (size : ∀ i∈A, (B i).card ≤ C) {p q ε γ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hq1 : q ≤ 1) (active : ∀ i∈A, activeProb (blockEdges B i) q = p)
    (he : 0 < ε) (he1 : ε ≤ 1) (gap : 2*ε ≤ γ) (reg : Regular R ε p X Y)
    (baseLower : γ*p ≤ density R X Y) (nx : 0 < X.card) (ny : 0 < Y.card)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤
      ε^4*p*q*(X.card:ℝ)*Y.card) :
    conditionalBad B blocks A q (fun E =>
      let F := R ⊓ fromEdgeSet (E : Set (Sym2 V))
      ¬ (Regular F (4*ε) q X Y ∧ (γ/2)*q ≤ density F X Y)) ≤
      2*Real.exp (-(Fintype.card V:ℝ)) := by
  let js := tests ε X Y
  let m := ε^4*p*q*(X.card:ℝ)*Y.card
  let cap : ℝ := C.choose 2
  let P (j : Finset V × Finset V) (E : Finset (Sym2 V)) :=
    ε*q < |density (R ⊓ fromEdgeSet (E : Set (Sym2 V))) j.1 j.2 - (q/p)*density R j.1 j.2|
  have cap_pos : 0 < cap := by dsimp [cap]; exact_mod_cast Nat.choose_pos hC
  have pos (i) (hi : i ∈ A) : 0 < activeProb (blockEdges B i) q := (active i hi).symm ▸ hp
  have nonneg (E : Finset (Sym2 V)) (_ : E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) :
      0 ≤ conditionalOutcome B blocks A E q := by
    unfold conditionalOutcome
    exact mul_nonneg (Finset.prod_nonneg fun i hi => cond_nonneg _ _ hq.le hq1 (pos i hi))
      (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
  have every (j : Finset V × Finset V) (hj : j ∈ js) :
      conditionalBad B blocks A q (P j) ≤ 2*Real.exp (-m/(6*cap)) := by
    rcases j with ⟨U,W⟩
    obtain ⟨ux,wy,u,w⟩ := mem_tests.mp hj
    have old := reg.2 U ux W wy u w
    have lower : ε*p ≤ density R U W := by
      nlinarith only [(abs_le.mp old).1, baseLower, mul_le_mul_of_nonneg_right gap hp.le]
    have upos : 0 < U.card := by
      exact_mod_cast (mul_pos he (by exact_mod_cast nx : 0 < (X.card:ℝ))).trans_le u
    have wpos : 0 < W.card := by
      exact_mod_cast (mul_pos he (by exact_mod_cast ny : 0 < (Y.card:ℝ))).trans_le w
    have area := mul_le_mul u w (mul_nonneg he.le (Nat.cast_nonneg _)) (Nat.cast_nonneg U.card)
    have exponent : m ≤ ε^2*p*q*(U.card:ℝ)*W.card := by
      dsimp only [m]
      nlinarith only [mul_le_mul_of_nonneg_left area (mul_nonneg (mul_nonneg (sq_nonneg ε) hp.le) hq.le)]
    have fixed := AdditiveRedCut.fixed_cut B blocks A design sub R hR U W
      (reg.1.mono ux wy) upos wpos hC size hp hq.le hq1 active he lower
    exact fixed.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg exponent) (by positivity))) (by norm_num))
  have union : conditionalBad B blocks A q (fun E => ∃ j∈js, P j E) ≤
      ∑ j∈js, conditionalBad B blocks A q (P j) := by
    unfold conditionalBad
    refine le_trans (le_of_eq ?_) (RedCutStatistic.sum_union _ _ nonneg js P)
    apply Finset.sum_congr rfl
    intro E _
    by_cases hit : ∃ j∈js, P j E <;> simp only [hit, if_true, if_false]
  calc
    _ ≤ conditionalBad B blocks A q (fun E => ∃ j∈js, P j E) := by
      apply bad_mono B blocks A hq.le hq1 pos
      intro E fail
      obtain ⟨U,ux,W,wy,u,w,err⟩ :=
        additive_transfer_failure R _ X Y he he1 hp hq gap reg baseLower fail
      exact ⟨(U,W),mem_tests.mpr ⟨ux,wy,u,w⟩,err⟩
    _ ≤ _ := union
    _ ≤ ∑ _j ∈ js, 2*Real.exp (-m/(6*cap)) := Finset.sum_le_sum every
    _ = (js.card:ℝ)*(2*Real.exp (-m/(6*cap))) := by simp
    _ ≤ _ := by
      have bound := RedCutStatistic.exponentially_small_family (ν := 1) (m := m) cap_pos (test_count ε X Y)
        (by simpa only [one_pow,one_mul] using threshold)
      simpa only [one_pow,one_mul] using bound

end SteinerAdditivePair