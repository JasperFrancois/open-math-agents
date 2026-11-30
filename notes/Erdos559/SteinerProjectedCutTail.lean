import notes.Erdos559.SteinerConditionalPieces
import notes.Erdos559.SteinerLayerConditionalLaw
import notes.Erdos559.SteinerProjectionOverlap

/-!
# A conditional tail bound on a projected red cut

For Claim 7 in Lemma 5.23 of Draganić and Petrova, *Size-Ramsey numbers of
graphs with maximum degree three*, https://arxiv.org/abs/2207.05048.

Fix the active block pairs, a red graph, and two disjoint vertex sets.
The marked tags have a conditional Chernoff bound. Projection gives an actual
simple graph and can lose up to `M = (d-1) * |repeatedEdges|` incidences on
either side of the comparison. The deterministic allowance `2M` in
`fixed_cut` accounts for those losses.
-/

open Finset SimpleGraph CrossPairCount BlockThinning
open SteinerBipartiteCells SteinerLayerMultiplicity SteinerLayerCoupling
open SteinerMultipleExposure SteinerProjectionOverlap
open scoped Classical BigOperators

namespace SteinerProjectedCutTail

variable {V I J : Type*}

noncomputable def baseCount (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (U W : Finset V) : ℝ := ((R ⊓ SteinerLayerCuts.graph B A).interedges U W).card

noncomputable def thinCount (D : Finset (I × Sym2 V)) (R : SimpleGraph V) (U W : Finset V) : ℝ :=
  ((R ⊓ fromEdgeSet (seen D : Set (Sym2 V))).interedges U W).card

noncomputable def loss [Fintype V] (B : I → J → Finset V) (L : Finset I)
    (A : Finset (I × Finset J)) (d : ℕ) : ℝ :=
  ((d-1)*(repeatedEdges B L A).card : ℕ)

theorem marked_restriction {Q : Type*} [DecidableEq Q] (D S : Finset (I × Q)) (K : Finset Q) (inside : D ⊆ S) :
    D ∩ marked S K = marked D K := by
  ext z
  simp only [marked, Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,inside h.1,h.2⟩⟩

theorem fixed_cut [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    (C : ℕ) (size : ∀ i∈L, ∀ j∈labels i, (B i j).card = C)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (R : SimpleGraph V)
    (U W : Finset V) (disj : Disjoint U W) (d : ℕ) (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d)
    {p q ν : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqp : q ≤ p)
    (law : p = 1-(1-q)^(C^2)) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    SteinerConditionalPieces.eventMass (taggedPool B) A q (fun D =>
      ν*(q/p)*baseCount B A R U W + 2*loss B L A d <
        |thinCount D R U W - (q/p)*baseCount B A R U W|) ≤
      2*Real.exp (-(ν^2*((q/p)*baseCount B A R U W))/(6*(C:ℝ)^2)) := by
  let part := taggedPool B
  let K := across R U W
  let S := activePool B A
  let T := marked S K
  let r := q/p
  let b := baseCount B A R U W
  let M := loss B L A d
  have cpos : 0 < C := by
    by_contra! h
    have hc : C = 0 := by omega
    rw [hc] at law
    simp at law
    linarith
  have r0 : 0 ≤ r := div_nonneg hq hp.le
  have r1 : r ≤ 1 := (div_le_one hp).mpr hqp
  have m0 : 0 ≤ M := Nat.cast_nonneg _
  have split : (A : Set (I × Finset J)).PairwiseDisjoint part :=
    fun z hz z' hz' ne => pool_partition L labels B matching (sub hz) (sub hz') ne
  have blockSize (z : I × Finset J) (hz : z ∈ A) : (part z).card = C^2 := by
    obtain ⟨hi,pair⟩ := (mem_cells L labels z).mp (sub hz)
    change (tagged z.1 (pool (B z.1) z.2)).card = _
    rw [card_tagged, pool_card (B z.1) (labels z.1) (matching _ hi) (size _ hi) pair]
  have active (z) (hz : z∈A) : activeProb (part z) q = p := by
    rw [activeProb,blockSize z hz,law]
  have full := marked_bounds B L labels A sub S Finset.Subset.rfl K cap
  rw [full_cut_count B A R U W disj] at full
  have bt : b ≤ (T.card : ℝ) := by
    dsimp only [b,baseCount,T,S,K]; exact_mod_cast full.1
  have tb : (T.card : ℝ) ≤ b+M := by
    dsimp only [b,baseCount,T,S,K,M,loss]; exact_mod_cast full.2
  let bad (D : Finset (I × Sym2 V)) :=
    ((D ∩ T).card : ℝ) ≤ (1-ν)*r*T.card ∨ (1+ν)*r*T.card ≤ ((D ∩ T).card : ℝ)
  have imp (D : Finset (I × Sym2 V)) (inside : D ⊆ S)
      (error : ν*r*b + 2*M < |thinCount D R U W - r*b|) : bad D := by
    have thin := marked_bounds B L labels A sub D inside K cap
    rw [marked_cut_count D R U W disj] at thin
    have eqMark : D ∩ T = marked D K := marked_restriction D S K inside
    have yx : thinCount D R U W ≤ ((D ∩ T).card : ℝ) := by
      rw [eqMark]; dsimp only [thinCount,K]; exact_mod_cast thin.1
    have xy : ((D ∩ T).card : ℝ) ≤ thinCount D R U W+M := by
      rw [eqMark]; dsimp only [thinCount,K,M,loss]; exact_mod_cast thin.2
    by_contra good
    have both := not_or.mp good
    exact error.not_ge (SteinerLayerConditionalLaw.projection_error m0 r0 r1 hν.le hν1
      bt tb yx xy (le_of_not_ge both.1) (le_of_not_ge both.2))
  have eventBound :
      SteinerConditionalPieces.eventMass part A q
        (fun D => ν*r*b + 2*M < |thinCount D R U W - r*b|) ≤
      SteinerConditionalPieces.eventMass part A q bad := by
    unfold SteinerConditionalPieces.eventMass
    apply Finset.sum_le_sum
    intro D hD
    have pos : 0 ≤ SteinerConditionalPieces.outcomeMass part A q D :=
      Finset.prod_nonneg fun j hj => cond_nonneg _ _ hq hq1 ((active j hj).symm ▸ hp)
    by_cases err : ν*r*b + 2*M < |thinCount D R U W - r*b|
    · simp [err,imp D (Finset.mem_powerset.mp hD) err]
    · simp only [if_neg err]; split_ifs <;> simp [pos]
  have hK : 0 < (C:ℝ)^2 := by positivity
  have bounded (z) (hz : z∈A) : ((part z ∩ T).card:ℝ) ≤ (C:ℝ)^2 := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq (blockSize z hz)
  have markedTail := SteinerConditionalPieces.marked_edges_tail part A split T (Finset.filter_subset ..)
    hp hq hq1 active hK bounded hν hν1
  have tail : SteinerConditionalPieces.eventMass part A q bad ≤
      2*Real.exp (-(ν^2*(r*T.card))/(6*(C:ℝ)^2)) := by
    simpa only [bad,mul_assoc,r] using markedTail
  have mScaled := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bt r0) (sq_nonneg ν)
  exact (eventBound.trans tail).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg mScaled) (by positivity))) (by norm_num))

end SteinerProjectedCutTail