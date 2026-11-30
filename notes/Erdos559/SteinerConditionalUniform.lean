import notes.Erdos559.SteinerProjectedCutTail
import notes.Erdos559.SteinerLayerConditionalLaw

/-!
# Simultaneous conditional sampling estimates for large red cuts

Claim 7 in Lemma 5.23 of Draganić and Petrova,
https://arxiv.org/abs/2207.05048. The first-stage activations and red
colouring are fixed before the conditional draw. Testing every vertex-set
pair in one event permits choosing the cut after that draw.
-/

open Finset SimpleGraph SteinerConditionalPieces
open scoped Classical BigOperators

namespace SteinerConditionalUniform

variable {J E V : Type*} [DecidableEq E]

theorem point_nonneg (part : J → Finset E) (A : Finset J) {p q : ℝ} (hp : 0 < p)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (active : ∀ j ∈ A, BlockThinning.activeProb (part j) q = p)
    (D : Finset E) : 0 ≤ outcomeMass part A q D :=
  Finset.prod_nonneg fun j hj => BlockThinning.cond_nonneg _ _ hq hq1 ((active j hj).symm ▸ hp)

theorem event_mono (part : J → Finset E) (A : Finset J) (q : ℝ)
    (nn : ∀ D, 0 ≤ outcomeMass part A q D) {P Q : Finset E → Prop}
    (le : ∀ D, D ⊆ A.biUnion part → P D → Q D) :
    eventMass part A q P ≤ eventMass part A q Q := by
  apply Finset.sum_le_sum
  intro D hD
  by_cases hit : P D
  · simp only [if_pos hit,if_pos (le D (Finset.mem_powerset.mp hD) hit)]
    exact le_rfl
  · simp only [if_neg hit]
    split_ifs <;> simp [nn]

theorem event_nonneg (part : J → Finset E) (A : Finset J) (q : ℝ)
    (nn : ∀ D, 0 ≤ outcomeMass part A q D) (P : Finset E → Prop) :
    0 ≤ eventMass part A q P := by
  apply Finset.sum_nonneg
  intro D _
  split_ifs <;> simp [nn]

theorem union_cuts [Fintype V] (part : J → Finset E) (A : Finset J) (q : ℝ)
    (nn : ∀ D, 0 ≤ outcomeMass part A q D) (eligible : Finset V → Finset V → Prop)
    (bad : Finset V → Finset V → Finset E → Prop) (tail : ℝ) (nnTail : 0 ≤ tail)
    (per : ∀ U W, eligible U W → eventMass part A q (bad U W) ≤ tail) :
    eventMass part A q (fun D => ∃ U W, eligible U W ∧ bad U W D) ≤
      ((4:ℝ)^(Fintype.card V))*tail := by
  let tests := (Finset.univ : Finset (Finset V × Finset V)).filter fun z => eligible z.1 z.2
  have countNat : tests.card ≤ 4^(Fintype.card V) := by
    have card : (Finset.univ : Finset (Finset V × Finset V)).card = 4^Fintype.card V := by
      simp [Fintype.card_prod,Fintype.card_finset,←mul_pow]
    exact (Finset.card_le_card (show tests ⊆ (Finset.univ : Finset (Finset V × Finset V)) from Finset.filter_subset ..)).trans_eq card
  have count : (tests.card:ℝ) ≤ (4:ℝ)^Fintype.card V := by exact_mod_cast countNat
  calc
    _ ≤ eventMass part A q (fun D => ∃ z ∈ tests, bad z.1 z.2 D) := by
      apply event_mono part A q nn
      rintro D _ ⟨U,W,h,b⟩
      exact ⟨(U,W),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,b⟩
    _ ≤ ∑ z∈tests, eventMass part A q (bad z.1 z.2) := by
      have h := RedCutStatistic.sum_union (A.biUnion part).powerset (outcomeMass part A q)
        (fun D _ => nn D) tests (fun z => bad z.1 z.2)
      unfold eventMass
      convert h using 1
      apply Finset.sum_congr rfl
      intro D _
      by_cases hit : ∃ z ∈ tests, bad z.1 z.2 D <;> simp only [hit,if_true,if_false]
    _ ≤ ∑ _z∈tests,tail := Finset.sum_le_sum fun z hz => per _ _ (Finset.mem_filter.mp hz).2
    _ = (tests.card:ℝ)*tail := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right count nnTail

/-- Convert an error measured at the per-layer retention ratio into a
relative error at the exact union-rate ratio, once the cut is large. -/
theorem change_rate {y b r h η ν M H : ℝ} (b0 : 0 ≤ b) (H0 : 0 < H) (large : H ≤ b)
    (error : |y-r*b| ≤ η*r*b+2*M)
    (budget : η*r + |r-h| + 2*M/H ≤ ν*h) (M0 : 0 ≤ M) :
    |y-h*b| ≤ ν*h*b := by
  have overlap : 2*M ≤ (2*M/H)*b := calc
    _ = (2*M/H)*H := (div_mul_cancel₀ _ H0.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)
  have delta : |y-h*b| ≤ |y-r*b|+|r-h| * b := by
    rw [show y-h*b = (y-r*b)+(r-h)*b by ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul,abs_of_nonneg b0])
  linarith only [delta,error,overlap,mul_le_mul_of_nonneg_right budget b0]

open SteinerLayerCoupling SteinerLayerMultiplicity SteinerProjectedCutTail

variable {I : Type*} [Fintype V]

/-- Every disjoint cut with at least H red edges before thinning. -/
def Bad (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (H h ν : ℝ) (D : Finset (I × Sym2 V)) : Prop :=
  ∃ U W : Finset V, (Disjoint U W ∧ H ≤ baseCount B A R U W) ∧
    ν*h*baseCount B A R U W < |thinCount D R U W-h*baseCount B A R U W|

set_option maxHeartbeats 600000 in
theorem finite_claim7 (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    (C : ℕ) (hC : 0 < C) (size : ∀ i∈L, ∀ j∈labels i, (B i j).card = C)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (R : SimpleGraph V)
    (d : ℕ) (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d)
    {p q η ν H h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqp : q ≤ p)
    (law : p = 1-(1-q)^(C^2)) (hη : 0 < η) (hη1 : η ≤ 1) (hH : 0 < H)
    (budget : η*(q/p)+|q/p-h|+2*(loss B L A d)/H ≤ ν*h)
    (threshold : 6*(C:ℝ)^2*(Fintype.card V:ℝ)*(Real.log 4+1) ≤ η^2*((q/p)*H)) :
    eventMass (taggedPool B) A q (Bad B A R H h ν) ≤ 2*Real.exp (-(Fintype.card V:ℝ)) := by
  let r := q/p
  have r0 : 0 ≤ r := div_nonneg hq hp.le
  let tail := 2*Real.exp (-(η^2*(r*H))/(6*(C:ℝ)^2))
  have nn := point_nonneg (taggedPool B) A hp hq hq1 (by
    intro z hz
    obtain ⟨hl,pc⟩ := (mem_cells L labels z).mp (sub hz)
    rw [BlockThinning.activeProb,taggedPool,card_tagged,
      SteinerBipartiteCells.pool_card (B z.1) (labels z.1) (matching _ hl) (size _ hl) pc,law])
  have per (U W : Finset V) (ok : Disjoint U W ∧ H ≤ baseCount B A R U W) :
      eventMass (taggedPool B) A q (fun D => ν*h*baseCount B A R U W <
        |thinCount D R U W-h*baseCount B A R U W|) ≤ tail := by
    have single := fixed_cut B L labels matching C size A sub R U W ok.1 d cap hp hq hq1 hqp law hη hη1
    have implication (D : Finset (I × Sym2 V)) (_ : D ⊆ A.biUnion (taggedPool B))
        (fail : ν*h*baseCount B A R U W < |thinCount D R U W-h*baseCount B A R U W|) :
        η*r*baseCount B A R U W + 2*loss B L A d < |thinCount D R U W-r*baseCount B A R U W| := by
      by_contra! bounded
      exact (not_lt_of_ge (change_rate (hH.le.trans ok.2) hH ok.2 bounded budget
        (by unfold loss; positivity))) fail
    have cmp := event_mono (taggedPool B) A q nn implication
    refine cmp.trans (single.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ok.2 r0) (sq_nonneg _))) (by positivity)
  have both := union_cuts (taggedPool B) A q nn (fun U W => Disjoint U W ∧ H ≤ baseCount B A R U W)
    (fun U W D => ν*h*baseCount B A R U W < |thinCount D R U W-h*baseCount B A R U W|)
    tail (by dsimp [tail]; positivity) per
  refine both.trans ?_
  have bounded := RedCutStatistic.exponentially_small_family (k:=4^Fintype.card V)
    (n:=Fintype.card V) (ν:=η) (m:=r*H) (B:=(C:ℝ)^2) (by positivity) le_rfl threshold
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using bounded

end SteinerConditionalUniform
