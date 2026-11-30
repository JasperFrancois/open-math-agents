import notes.Erdos559.SteinerConditionalUniform
import notes.Erdos559.SteinerLayerUniformity
import notes.Erdos559.SteinerSubcutTransfer

/-!
# Regular pairs in the thinned union of matching layers

This module gives the deterministic transfer at the end of Lemma 5.23 in
Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). Fix an unthinned host and its red edges.
A cut of an ε-regular pair of density at least γP, with both classes of size
at least μn, has at least (γ−ε)P ε² μ² n² original red edges whenever the
subsets contain an ε fraction of their parent classes.

Thus simultaneous relative count control at the exact ratio Q/P guarantees
(4ε,Q)-regularity and density at least γQ/2 for every qualifying parent pair
in the projected union. The event inequality `bad_regular_le` compares the two
failures on the same conditional edge sample, so the parent classes may be
chosen after that sample. `parent_upper_of_uniform` obtains the required 2P
cap on red density from the original union's upper-uniformity estimate.
-/

open Finset SimpleGraph SparsePairs SteinerProjectedCutTail SteinerMultipleExposure SteinerLayerCoupling
open scoped Classical

namespace SteinerConditionalRegular
variable {I J V : Type*}

noncomputable abbrev baseGraph (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V) :=
  R ⊓ SteinerLayerCuts.graph B A

noncomputable abbrev thinGraph (R : SimpleGraph V) (D : Finset (I × Sym2 V)) :=
  R ⊓ fromEdgeSet (seen D : Set (Sym2 V))

noncomputable def cutoff (n : ℕ) (ε γ μ P : ℝ) : ℝ :=
  ((γ-ε)*ε^2*μ^2)*P*(n:ℝ)^2

/-- At fixed graph and fixed classes, the ordered cut is independent of the chosen decision procedure. -/
private theorem count_inst (G : SimpleGraph V) (U W : Finset V) (a b : DecidableRel G.Adj) :
    ((@SimpleGraph.interedges V G a U W).card:ℝ) = ((@SimpleGraph.interedges V G b U W).card:ℝ) := by
  rw [Subsingleton.elim a b]

/-- Every ε-large subcut of an eligible parent exceeds the Claim 7 threshold. -/
theorem subcut_large (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (n : ℕ) (hn : 0 < n) {ε γ μ P : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (gap : ε < γ) (hP : 0 < P)
    {X Y U W : Finset V} (hx : μ*(n:ℝ) ≤ X.card) (hy : μ*(n:ℝ) ≤ Y.card)
    (reg : Regular (baseGraph B A R) ε P X Y) (lower : γ*P ≤ density (baseGraph B A R) X Y)
    (ux : U ⊆ X) (wy : W ⊆ Y) (largeU : ε*(X.card:ℝ) ≤ U.card) (largeW : ε*(Y.card:ℝ) ≤ W.card) :
    cutoff n ε γ μ P ≤ baseCount B A R U W := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have positive := mul_pos hμ np
  have xpos : 0 < X.card := by exact_mod_cast positive.trans_le hx
  have ypos : 0 < Y.card := by exact_mod_cast positive.trans_le hy
  have count := marked_cut_lower (baseGraph B A R) hε reg lower xpos ypos ux wy largeU largeW
  have area := mul_le_mul hx hy positive.le (positive.trans_le hx).le
  have coef := mul_nonneg (mul_nonneg (sub_nonneg.mpr gap.le) hP.le) (sq_nonneg ε)
  calc
    _ = ((γ-ε)*P*ε^2)*((μ*(n:ℝ))*(μ*n)) := by unfold cutoff; ring
    _ ≤ ((γ-ε)*P*ε^2)*((X.card:ℝ)*Y.card) := mul_le_mul_of_nonneg_left area coef
    _ = (γ-ε)*P*ε^2*(X.card:ℝ)*Y.card := by ring
    _ ≤ _ := count
    _ = baseCount B A R U W := count_inst (baseGraph B A R) U W _ _

/-- A relative estimate on ordered red-edge counts is a relative density estimate on the same cut. -/
theorem cut_density (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (D : Finset (I × Sym2 V)) (U W : Finset V) (h ν : ℝ)
    (estimate : |thinCount D R U W - h*baseCount B A R U W| ≤ ν*h*baseCount B A R U W) :
    |density (thinGraph R D) U W - h*density (baseGraph B A R) U W| ≤
      ν*h*density (baseGraph B A R) U W := by
  let den : ℝ := (U.card:ℝ)*W.card
  have f : density (thinGraph R D) U W = thinCount D R U W/den :=
    SteinerSubcutTransfer.density_inst _ _ U W
  have g : density (baseGraph B A R) U W = baseCount B A R U W/den :=
    SteinerSubcutTransfer.density_inst _ _ U W
  have nn : 0 ≤ den := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    _ = |thinCount D R U W - h*baseCount B A R U W|/den := by
      rw [f,g,←mul_div_assoc,←sub_div,abs_div,abs_of_nonneg nn]
    _ ≤ (ν*h*baseCount B A R U W)/den := div_le_div_of_nonneg_right estimate nn
    _ = _ := by rw [g]; ring

theorem transfer (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (D : Finset (I × Sym2 V)) (n : ℕ) (hn : 0 < n) {ε γ μ P Q ν : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1) (gap : ε < γ) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hν : 0 ≤ ν) (slack : ν ≤ ε/2)
    (clean : ¬ SteinerConditionalUniform.Bad B A R (cutoff n ε γ μ P) (Q/P) ν D)
    {X Y : Finset V} (hx : μ*(n:ℝ) ≤ X.card) (hy : μ*(n:ℝ) ≤ Y.card)
    (reg : Regular (baseGraph B A R) ε P X Y) (lower : γ*P ≤ density (baseGraph B A R) X Y)
    (upper : density (baseGraph B A R) X Y ≤ 2*P) :
    Regular (thinGraph R D) (4*ε) Q X Y ∧ (γ/2)*Q ≤ density (thinGraph R D) X Y := by
  have good (U : Finset V) (ux : U ⊆ X) (W : Finset V) (wy : W ⊆ Y)
      (u : ε*(X.card:ℝ) ≤ U.card) (w : ε*(Y.card:ℝ) ≤ W.card) :
      |density (thinGraph R D) U W - (Q/P)*density (baseGraph B A R) U W| ≤
        ν*(Q/P)*density (baseGraph B A R) U W := by
    apply cut_density
    apply le_of_not_gt
    intro fails
    exact clean ⟨U,W,⟨reg.1.mono ux wy,subcut_large B A R n hn hμ hε gap hP hx hy reg lower ux wy u w⟩,fails⟩
  have result := thin_regular (baseGraph B A R) (thinGraph R D) X Y hε.le hε1 hP.le
    (div_nonneg hQ hP.le) hν slack (hε.trans gap).le reg upper lower good
  simpa only [div_mul_cancel₀ _ hP.ne'] using result

/-- Any violating parent pair. Regularity already includes disjointness of the parent classes. -/
def BadRegular (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (n : ℕ) (ε γ μ P Q : ℝ) (D : Finset (I × Sym2 V)) : Prop :=
  ∃ X Y : Finset V, μ*(n:ℝ) ≤ X.card ∧ μ*(n:ℝ) ≤ Y.card ∧
    Regular (baseGraph B A R) ε P X Y ∧ γ*P ≤ density (baseGraph B A R) X Y ∧
    density (baseGraph B A R) X Y ≤ 2*P ∧
    ¬ (Regular (thinGraph R D) (4*ε) Q X Y ∧ (γ/2)*Q ≤ density (thinGraph R D) X Y)

theorem bad_regular_imp (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (n : ℕ) (hn : 0 < n) {ε γ μ P Q ν : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1) (gap : ε < γ) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hν : 0 ≤ ν) (slack : ν ≤ ε/2) (D : Finset (I × Sym2 V))
    (bad : BadRegular B A R n ε γ μ P Q D) :
    SteinerConditionalUniform.Bad B A R (cutoff n ε γ μ P) (Q/P) ν D := by
  classical
  by_contra clean
  obtain ⟨X,Y,hx,hy,reg,low,upper,fail⟩ := bad
  exact fail (transfer B A R D n hn hμ hε hε1 gap hP hQ hν slack clean hx hy reg low upper)

/-- Compare the two events under the conditional block law, on exactly the same tagged draw. -/
theorem bad_regular_le [Fintype V] (B : I → J → Finset V) (A : Finset (I × Finset J))
    (R : SimpleGraph V) (n : ℕ) (hn : 0 < n) {ε γ μ P Q ν : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1) (gap : ε < γ) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hν : 0 ≤ ν) (slack : ν ≤ ε/2) (q : ℝ)
    (nn : ∀ D, 0 ≤ SteinerConditionalPieces.outcomeMass (taggedPool B) A q D) :
    SteinerConditionalPieces.eventMass (taggedPool B) A q (BadRegular B A R n ε γ μ P Q) ≤
      SteinerConditionalPieces.eventMass (taggedPool B) A q
        (SteinerConditionalUniform.Bad B A R (cutoff n ε γ μ P) (Q/P) ν) := by
  apply SteinerConditionalUniform.event_mono _ _ _ nn
  exact fun D _ bad => bad_regular_imp B A R n hn hμ hε hε1 gap hP hQ hν slack D bad

/-- On a large parent cut to which upper-uniformity applies, a red subgraph inherits the 2P cap. -/
theorem parent_upper_of_uniform (B : I → J → Finset V) (L : Finset I) (A : Finset (I × Finset J))
    (R : SimpleGraph V) (X Y : Finset V) {p η : ℝ} (hη : η ≤ 1)
    (hP : 0 ≤ SteinerUnionRate.unionRate L.card p) (nx : 0 < X.card) (ny : 0 < Y.card)
    (upper : ¬ SteinerLayerUniformity.Bad B L p η X Y A) :
    density (baseGraph B A R) X Y ≤ 2*SteinerUnionRate.unionRate L.card p := by
  let P := SteinerUnionRate.unionRate L.card p
  have subset : (baseGraph B A R).interedges X Y ⊆ (SteinerLayerCuts.graph B A).interedges X Y := by
    rintro ⟨x,y⟩ h
    rw [SimpleGraph.mk_mem_interedges_iff] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  have red : baseCount B A R X Y ≤ (((SteinerLayerCuts.graph B A).interedges X Y).card:ℝ) := by
    unfold baseCount
    exact_mod_cast Finset.card_le_card subset
  have cap := le_of_not_gt upper
  change (((SteinerLayerCuts.graph B A).interedges X Y).card:ℝ) ≤ (1+η)*P*((X.card:ℝ)*Y.card) at cap
  have denom : 0 < (X.card:ℝ)*(Y.card:ℝ) := mul_pos (by exact_mod_cast nx) (by exact_mod_cast ny)
  have eqn : density (baseGraph B A R) X Y = baseCount B A R X Y/((X.card:ℝ)*Y.card) :=
    SteinerSubcutTransfer.density_inst _ _ X Y
  rw [eqn]
  apply (div_le_iff₀ denom).mpr
  exact (red.trans cap).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 1+η ≤ 2) hP) denom.le)

end SteinerConditionalRegular
