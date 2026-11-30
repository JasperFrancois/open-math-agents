import notes.Erdos559.SteinerUpperUniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Field

/-!
# Sampling and thinning Steiner clique blocks

Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
§5.1 (https://arxiv.org/abs/2207.05048), choose the cliques of a pair design
independently, then thin the active cliques to obtain an independent-edge graph.

* **Lemma 5.4.** The edge count is the sum of the clique sizes in edges.
  `SteinerLemma54.badMass_le_inv` gives a finite failure bound of `1/n` when
  `p*n² ≥ 24*choose(C,2)*log(n)/γ²`. `SteinerLemma54.lemma54` gives convergence
  to zero along growing designs satisfying this threshold.
* **Definition 5.5 and Lemma 5.6.** Activate a block of `b` edges with probability
  `p = 1-(1-q)^b`. Given activation, draw a Bernoulli-`q` subset conditioned on
  being nonempty. Summing over all active-block choices gives the ordinary
  independent-edge probability of each labelled graph in `PaperBlockThinning.graph_law`.
* **Lemma 5.7.** Each edge in an active block has conditional marginal `q/p`
  (`BlockThinning.cond_marginal`), tending to `1/b` as `q` tends to zero
  from above for fixed positive `b` (`RamseyBlockActivation.ratio_limit`).
* **Examples.** Affine lines over a finite field give pair designs. A prime
  field of order `q` in dimension `d` gives blocks of size `q` on `q^d` points
  (`AffineSteiner.prime_power_design`).

The edge-count and sampling theorems take the pair design as a hypothesis.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

/-! ## The edge budget -/

namespace SteinerEdgeBudget
open SteinerCut FiniteBernoulli
variable {V I : Type*}

/-- The complete graph on `S`, embedded in the ambient vertex type. -/
noncomputable def cliqueOn (S : Finset V) : SimpleGraph V :=
  (⊤ : SimpleGraph S).map (Function.Embedding.subtype (· ∈ S))

theorem cliqueOn_adj (S : Finset V) (x y : V) :
    (cliqueOn S).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  rw [cliqueOn, SimpleGraph.map_adj]
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact ⟨fun he => h.ne (Subtype.ext he), u.property, v.property⟩
  · rintro ⟨h,hx,hy⟩
    exact ⟨⟨x,hx⟩, ⟨y,hy⟩, fun he => h (congrArg Subtype.val he), rfl, rfl⟩

theorem cliqueOn_count (S : Finset V) : (cliqueOn S).edgeSet.ncard = S.card.choose 2 := by
  classical
  let f := Function.Embedding.subtype (· ∈ S)
  change ((⊤ : SimpleGraph S).map f).edgeSet.ncard = _
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective,
    Set.ncard_eq_toFinset_card']
  change (⊤ : SimpleGraph S).edgeFinset.card = _
  simpa only [Fintype.card_coe] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := ↥S))

theorem selected_edges [Fintype V] (B : I → Finset V) (blocks selected : Finset I)
    (design : PairDesign B blocks) (sel : selected ⊆ blocks) :
    (blockGraph B selected).edgeSet.ncard = ∑ i ∈ selected, (B i).card.choose 2 := by
  classical
  induction selected using Finset.induction_on with
  | empty =>
    have empty : blockGraph B ∅ = ⊥ := by ext; simp [blockGraph]
    simp [empty]
  | @insert i rest hi ih =>
    have subset : rest ⊆ blocks := fun _ hx => sel (Finset.mem_insert_of_mem hx)
    have heq : blockGraph B (insert i rest) = cliqueOn (B i) ⊔ blockGraph B rest := by
      ext x y
      change (x ≠ y ∧ ∃ j ∈ insert i rest, x ∈ B j ∧ y ∈ B j) ↔
        (cliqueOn (B i)).Adj x y ∨ (x ≠ y ∧ ∃ j ∈ rest, x ∈ B j ∧ y ∈ B j)
      rw [cliqueOn_adj]
      simp only [Finset.mem_insert]
      aesop
    have dis : Disjoint (cliqueOn (B i)).edgeSet (blockGraph B rest).edgeSet := by
      refine Set.disjoint_left.mpr ?_
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro a b
        obtain ⟨hne,hx,hy⟩ := (cliqueOn_adj (B i) x y).mp a
        obtain ⟨_,j,hj,hxj,hyj⟩ := b
        have ij : i = j := (design x y hne).unique
          ⟨sel (Finset.mem_insert_self ..), hx, hy⟩ ⟨subset hj, hxj, hyj⟩
        exact hi (ij.symm ▸ hj)
    rw [heq, SimpleGraph.edgeSet_sup, Set.ncard_union_eq dis, cliqueOn_count, ih subset,
      Finset.sum_insert hi]

theorem all_edges [Fintype V] (B : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks) :
    ∑ i ∈ blocks, (B i).card.choose 2 = (Fintype.card V).choose 2 := by
  classical
  have full : blockGraph B blocks = ⊤ := by
    ext x y
    constructor
    · exact fun h => h.1
    · intro h
      obtain ⟨i, hi, _⟩ := design x y h
      exact ⟨h, i, hi⟩
  rw [← selected_edges B blocks blocks design (fun _ hi => hi), full, Set.ncard_eq_toFinset_card']
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)

theorem uniform_selected_edges [Fintype V] (B : I → Finset V) (blocks selected : Finset I)
    (design : PairDesign B blocks) (sel : selected ⊆ blocks) (C : ℕ)
    (uniform : ∀ i ∈ blocks, (B i).card = C) :
    (blockGraph B selected).edgeSet.ncard = selected.card * C.choose 2 := by
  rw [selected_edges B blocks selected design sel]
  calc
    _ = ∑ _i ∈ selected, C.choose 2 :=
      Finset.sum_congr rfl fun i hi => by rw [uniform i (sel hi)]
    _ = _ := by simp

theorem edge_budget_upper_tail [DecidableEq I] [Fintype V] (B : I → Finset V) (blocks : Finset I)
    (design : PairDesign B blocks) {C : ℕ} (hC : 2 ≤ C) (size : ∀ i ∈ blocks, (B i).card ≤ C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    eventMass blocks p (fun A =>
      (1+γ)*p*((Fintype.card V).choose 2 : ℝ) < ((blockGraph B A).edgeSet.ncard : ℝ))
      ≤ Real.exp (-(γ^2*p*((Fintype.card V).choose 2 : ℝ))/(6*(C.choose 2 : ℝ))) := by
  classical
  let w := fun i => ((B i).card.choose 2 : ℝ)
  have tot : ∑ i ∈ blocks,w i = ((Fintype.card V).choose 2 : ℝ) := by
    dsimp [w]; exact_mod_cast all_edges B blocks design
  have fit : ∀ i ∈ blocks, 0 ≤ w i ∧ w i ≤ (C.choose 2 : ℝ) := by
    intro i hi
    dsimp only [w]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.choose_le_choose 2 (size i hi)⟩
  have to_tail : eventMass blocks p (fun A =>
      (1+γ)*p*((Fintype.card V).choose 2 : ℝ) < ((blockGraph B A).edgeSet.ncard : ℝ)) ≤
      eventMass blocks p (fun A => (1+γ)*p*(∑ i ∈ blocks,w i) ≤ ∑ i ∈ A,w i) := by
    apply event_mono blocks hp hp1
    intro A hA hit
    have count : ((blockGraph B A).edgeSet.ncard : ℝ) = ∑ i ∈ A,w i := by
      dsimp [w]; exact_mod_cast selected_edges B blocks A design hA
    rw [tot,←count]
    exact hit.le
  rw [event_upperMass] at to_tail
  have pos : (0 : ℝ) < C.choose 2 := by exact_mod_cast Nat.choose_pos hC
  have bound := to_tail.trans (RamseyWeightedChernoff.bernoulli_upper_tail blocks w hp hp1 hγ hγ1 pos fit)
  simpa only [tot] using bound

end SteinerEdgeBudget

namespace SteinerLemma54

open Filter Real SteinerEdgeBudget SteinerCut FiniteBernoulli
open scoped Topology

theorem square_le_four_choose (n : ℕ) (hn : 2 ≤ n) : n^2 ≤ 4*n.choose 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases small : n < 2
    · have h : n = 1 := by omega
      subst n
      decide
    · have h := ih (by omega)
      have step : (n+1).choose 2 = n + n.choose 2 := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      rw [step]
      nlinarith only [h, show 2 ≤ n by omega]

theorem twice_choose_le_square (n : ℕ) : 2*n.choose 2 ≤ n^2 := by
  rw [Nat.choose_two_right, pow_two]
  exact (show 2 * (n*(n-1)/2) ≤ n*(n-1) by omega).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))

theorem upper_budget (n : ℕ) {p γ : ℝ} (hp : 0 ≤ p) (hγ : γ ≤ 1) :
    (1+γ)*p*(n.choose 2 : ℝ) ≤ (n:ℝ)^2*p := by
  have h : 2*(n.choose 2 : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast twice_choose_le_square n
  calc
    _ ≤ 2*p*(n.choose 2 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hp) (Nat.cast_nonneg _)
    _ = (2*(n.choose 2 : ℝ))*p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hp

theorem exponent_le_inv (n C : ℕ) (hn : 2 ≤ n) (hC : 2 ≤ C) {p γ : ℝ}
    (hp : 0 ≤ p) (hγ : 0 < γ)
    (threshold : 24*(C.choose 2 : ℝ)*Real.log n/γ^2 ≤ p*(n:ℝ)^2) :
    Real.exp (-(γ^2*p*(n.choose 2 : ℝ))/(6*(C.choose 2 : ℝ))) ≤ 1/(n:ℝ) := by
  have hc : 0 < (C.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hC
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (n:ℝ)^2 ≤ 4*(n.choose 2 : ℝ) := by exact_mod_cast square_le_four_choose n hn
  have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg γ) hp)
  have ht := (div_le_iff₀ (sq_pos_of_pos hγ)).mp threshold
  have hlog : Real.log (n:ℝ) ≤ γ^2*p*(n.choose 2 : ℝ)/(6*(C.choose 2 : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 6*(C.choose 2 : ℝ))).mpr
    nlinarith only [hmul, ht]
  calc
    _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hlog)
    _ = _ := by rw [Real.exp_neg, Real.exp_log hn0, one_div]

noncomputable def badMass {I V : Type*} [DecidableEq I] [Fintype V] (B : I → Finset V)
    (blocks : Finset I) (p γ : ℝ) : ℝ :=
  eventMass blocks p (fun A =>
    (1+γ)*p*((Fintype.card V).choose 2 : ℝ) < ((blockGraph B A).edgeSet.ncard : ℝ))

theorem badMass_le_inv {V I : Type*} [Fintype V] [DecidableEq I] (B : I → Finset V)
    (blocks : Finset I) (design : PairDesign B blocks) (hn : 2 ≤ Fintype.card V)
    {C : ℕ} (hC : 2 ≤ C) (size : ∀ i ∈ blocks, (B i).card ≤ C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (threshold : 24*(C.choose 2 : ℝ)*Real.log (Fintype.card V)/γ^2 ≤ p*(Fintype.card V : ℝ)^2) :
    badMass B blocks p γ ≤ 1/(Fintype.card V : ℝ) :=
  (edge_budget_upper_tail B blocks design hC size hp hp1 hγ.le hγ1).trans
    (exponent_le_inv _ _ hn hC hp hγ threshold)

theorem lemma54 {V I : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (I j)]
    (B : ∀ j, I j → Finset (V j)) (blocks : ∀ j, Finset (I j))
    (design : ∀ j, PairDesign (B j) (blocks j)) {C : ℕ} (hC : 2 ≤ C)
    (size : ∀ j i, i ∈ blocks j → (B j i).card ≤ C)
    (growing : Tendsto (fun j => Fintype.card (V j)) atTop atTop)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (threshold : ∀ᶠ j in atTop,
      24*(C.choose 2 : ℝ)*Real.log (Fintype.card (V j))/γ^2 ≤ p j*(Fintype.card (V j) : ℝ)^2) :
    Tendsto (fun j => badMass (B j) (blocks j) (p j) γ) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun j => event_nonneg (blocks j) (hp j) (hp1 j) _)
      _ (tendsto_one_div_atTop_nhds_zero_nat.comp growing)
  filter_upwards [growing.eventually_ge_atTop 2, threshold] with j hj ht
  exact badMass_le_inv (B j) (blocks j) (design j) hj hC (size j) (hp j) (hp1 j) hγ hγ1 ht

end SteinerLemma54

/-! ## Conditioning a block on being nonempty -/

namespace BlockThinning
open FiniteBernoulli

variable {ι : Type*} [DecidableEq ι]

noncomputable def activeProb (s : Finset ι) (q : ℝ) : ℝ := 1 - (1-q)^s.card

noncomputable def condMass (s A : Finset ι) (q : ℝ) : ℝ :=
  if A = ∅ then 0 else mass s A q / activeProb s q

theorem cond_nonneg (s A : Finset ι) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hα : 0 < activeProb s q) : 0 ≤ condMass s A q := by
  unfold condMass
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mass_nonneg s A hq hq1) hα.le

/-- Inactivation returns the empty set, while activation uses the conditional law. -/
theorem mix_recovers (s A : Finset ι) (q : ℝ) (hα : 0 < activeProb s q) :
    (if A = ∅ then 1-activeProb s q else 0) + activeProb s q * condMass s A q =
      mass s A q := by
  by_cases h : A = ∅
  · subst A
    simp [condMass, activeProb, mass]
  · simp only [condMass, h, ↓reduceIte, zero_add]
    field_simp [hα.ne']

theorem cond_sum (s : Finset ι) (q : ℝ) (hα : 0 < activeProb s q) :
    ∑ A ∈ s.powerset, condMass s A q = 1 := by
  classical
  have mix : ∑ A ∈ s.powerset,
      ((if A = ∅ then 1-activeProb s q else 0) + activeProb s q * condMass s A q) = 1 := by
    simpa only [mix_recovers s _ q hα] using mass_sum s q
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at mix
  have atom : ∑ A ∈ s.powerset, (if A = ∅ then 1-activeProb s q else 0) =
      1-activeProb s q := by simp
  rw [atom] at mix
  apply mul_left_cancel₀ hα.ne'
  linarith

/-- The unconditioned marginal probability of selecting any edge in this block. -/
theorem bernoulli_marginal (s : Finset ι) (q : ℝ) {e : ι} (he : e ∈ s) :
    ∑ A ∈ s.powerset, (if e ∈ A then mass s A q else 0) = q := by
  classical
  let g : ι → ℝ := fun i => if i = e then 0 else 1-q
  calc
    _ = ∏ i ∈ s, (q + g i) := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro A hA
      by_cases included : e ∈ A
      · have right : ∏ i ∈ s \ A, g i = ∏ _i ∈ s \ A, (1-q) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          have hne : i ≠ e := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ included)
          simp only [g, if_neg hne]
        simp only [if_pos included, mass, right, Finset.prod_const]
      · have mem : e ∈ s \ A := Finset.mem_sdiff.mpr ⟨he,included⟩
        have zero : ∏ i ∈ s \ A, g i = 0 :=
          Finset.prod_eq_zero mem (by simp [g])
        simp only [if_neg included,zero,mul_zero]
    _ = q := by
      rw [Finset.prod_eq_single e]
      · simp [g]
      · intro i _ hi
        simp only [g, if_neg hi]
        ring
      · exact fun h => False.elim (h he)

theorem cond_marginal (s : Finset ι) (q : ℝ) {e : ι} (he : e ∈ s)
    (hα : 0 < activeProb s q) :
    ∑ A ∈ s.powerset, (if e ∈ A then condMass s A q else 0) = q / activeProb s q := by
  classical
  calc
    _ = ∑ A ∈ s.powerset, (if e ∈ A then mass s A q else 0) / activeProb s q := by
      refine Finset.sum_congr rfl (fun A _ => ?_)
      by_cases included : e ∈ A
      · simp only [if_pos included, condMass, if_neg (Finset.ne_empty_of_mem included)]
      · simp only [if_neg included, zero_div]
    _ = (∑ A ∈ s.powerset, (if e ∈ A then mass s A q else 0)) / activeProb s q :=
      by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = _ := (div_left_inj' hα.ne').mpr (bernoulli_marginal s q he)

end BlockThinning

namespace FiniteBernoulli
variable {ι : Type*} [DecidableEq ι]
theorem sum_inter_card {I : Type*} (s : Finset I) (B : I → Finset ι)
    (disj : (s : Set I).PairwiseDisjoint B) (A : Finset ι) (hA : A ⊆ s.biUnion B) :
    ∑ i ∈ s, (A ∩ B i).card = A.card := by
  have h : (s : Set I).PairwiseDisjoint (fun i => A ∩ B i) :=
    fun i hi j hj hij => (disj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion h, ← Finset.inter_biUnion, Finset.inter_eq_left.mpr hA]

theorem mass_block_product {I : Type*} (s : Finset I) (B : I → Finset ι)
    (disj : (s : Set I).PairwiseDisjoint B) (E : Finset ι) (hE : E ⊆ s.biUnion B) (q : ℝ) :
    (∏ i ∈ s, mass (B i) (E ∩ B i) q) = mass (s.biUnion B) E q := by
  have localComplement (i : I) (hi : i ∈ s) : B i \ (E ∩ B i) = (s.biUnion B \ E) ∩ B i := by
    ext x
    have inc : x ∈ B i → x ∈ s.biUnion B := fun hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h0 : ∑ i ∈ s, (B i \ (E ∩ B i)).card = (s.biUnion B \ E).card := calc
    _ = ∑ i ∈ s, ((s.biUnion B \ E) ∩ B i).card :=
      Finset.sum_congr rfl (fun i hi => congrArg Finset.card (localComplement i hi))
    _ = _ := sum_inter_card s B disj _ Finset.sdiff_subset
  simp only [mass, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_inter_card s B disj E hE, h0]

end FiniteBernoulli

/-! ## The partition of unordered edges -/

namespace SteinerEdgePartition
open SteinerCut SteinerEdgeBudget SimpleGraph
variable {V I : Type*} [Fintype V]

noncomputable def blockEdges (B : I → Finset V) (i : I) : Finset (Sym2 V) :=
  (cliqueOn (B i)).edgeFinset

theorem disjoint_edges (B : I → Finset V) (s : Finset I) (design : PairDesign B s) :
    (s : Set I).PairwiseDisjoint (blockEdges B) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro a b
    have ha := (cliqueOn_adj (B i) x y).mp ((cliqueOn (B i)).mem_edgeFinset.mp a)
    have hb := (cliqueOn_adj (B j) x y).mp ((cliqueOn (B j)).mem_edgeFinset.mp b)
    exact hij ((design x y ha.1).unique ⟨hi,ha.2⟩ ⟨hj,hb.2⟩)

theorem union_edges (B : I → Finset V) (s : Finset I) (design : PairDesign B s) :
    s.biUnion (blockEdges B) = (⊤ : SimpleGraph V).edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    change (∃ i ∈ s, _) ↔ x ≠ y
    constructor
    · rintro ⟨i,hi,h⟩
      exact ((cliqueOn_adj (B i) x y).mp ((cliqueOn (B i)).mem_edgeFinset.mp h)).1
    · intro hxy
      obtain ⟨i,hi,hx,hy⟩ := (design x y hxy).exists
      exact ⟨i,hi,(cliqueOn (B i)).mem_edgeFinset.mpr ((cliqueOn_adj (B i) x y).mpr ⟨hxy,hx,hy⟩)⟩

theorem complete_edge_mass (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    (E : Finset (Sym2 V)) (hE : E ⊆ (⊤ : SimpleGraph V).edgeFinset) (q : ℝ) :
    (∏ i ∈ s, FiniteBernoulli.mass (blockEdges B i) (E ∩ blockEdges B i) q) =
      FiniteBernoulli.mass (⊤ : SimpleGraph V).edgeFinset E q := by
  rw [← union_edges B s design] at hE ⊢
  exact FiniteBernoulli.mass_block_product s (blockEdges B) (disjoint_edges B s design) E hE q

end SteinerEdgePartition

/-! ## The thinning law and its limiting marginal -/

open Filter Topology
namespace RamseyBlockActivation

def geom (k : ℕ) (q : ℝ) : ℝ := ∑ i ∈ Finset.range k, (1-q)^i

theorem activation_eq (k : ℕ) (q : ℝ) : 1-(1-q)^k = q*geom k q := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    simp only [geom, Finset.sum_range_succ, pow_succ] at *
    linarith only [show 1 - ((1-q)^k)*(1-q) = (1-(1-q)^k)+q*((1-q)^k) by ring,
      show q*((∑ i ∈ Finset.range k, (1-q)^i)+(1-q)^k) =
        q*(∑ i ∈ Finset.range k, (1-q)^i)+q*(1-q)^k by ring, ih]

theorem ratio_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun q : ℝ => q / (1-(1-q)^k)) (𝓝[>] 0) (𝓝 (1/(k:ℝ))) := by
  have hz : geom k 0 = (k:ℝ) := by simp [geom]
  have hg : Continuous (geom k) := by unfold geom; fun_prop
  have nonzero : geom k 0 ≠ 0 := by rw [hz]; exact_mod_cast hk.ne'
  have invc : ContinuousAt (fun q : ℝ => 1 / geom k q) 0 :=
    continuousAt_const.div hg.continuousAt nonzero
  have tend : Tendsto (fun q : ℝ => 1/geom k q) (𝓝[>] 0) (𝓝 (1/(k:ℝ))) := by
    simpa only [hz] using invc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  apply tend.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have qpos : 0 < q := hq
  rw [activation_eq]
  by_cases z : geom k q = 0
  · simp [z]
  · field_simp [z, qpos.ne']

end RamseyBlockActivation

namespace PaperBlockThinning
open FiniteBernoulli BlockThinning SimpleGraph SteinerCut SteinerEdgePartition
open scoped Classical

noncomputable def twoStageMass {I V : Type*} [Fintype V] (B : I → Finset V)
    (s : Finset I) (E : Finset (Sym2 V)) (p q : ℝ) : ℝ :=
  ∑ A ∈ s.powerset,
    (∏ i ∈ A, p * condMass (blockEdges B i) (E ∩ blockEdges B i) q) *
    ∏ i ∈ s \ A, (if E ∩ blockEdges B i = ∅ then 1-p else 0)

theorem all_outcomes {I V : Type*} [Fintype V] (B : I → Finset V) (s : Finset I)
    (design : PairDesign B s) (E : Finset (Sym2 V)) (hE : E ⊆ (⊤ : SimpleGraph V).edgeFinset)
    {p q : ℝ} (positive : 0 < p) (active : ∀ i ∈ s, p = activeProb (blockEdges B i) q) :
    twoStageMass B s E p q = mass (⊤ : SimpleGraph V).edgeFinset E q := by
  unfold twoStageMass
  rw [← Finset.prod_add]
  refine Eq.trans (Finset.prod_congr rfl (g := fun i => mass (blockEdges B i) (E ∩ blockEdges B i) q) ?_)
    (complete_edge_mass B s design E hE q)
  intro i hi
  rw [active i hi, add_comm]
  exact mix_recovers _ _ _ ((active i hi).symm ▸ positive)

theorem graph_law {I V : Type*} [Fintype V] (B : I → Finset V) (s : Finset I)
    (design : PairDesign B s) {C : ℕ} (uniform : ∀ i ∈ s, (B i).card = C)
    (H : SimpleGraph V) {p q : ℝ} (positive : 0 < p)
    (rel : p = 1-(1-q)^(C.choose 2)) :
    twoStageMass B s H.edgeFinset p q = q^H.edgeFinset.card *
      (1-q)^((Fintype.card V).choose 2-H.edgeFinset.card) := by
  have sub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have active (i) (hi : i ∈ s) : p = activeProb (blockEdges B i) q := by
    have sz : (blockEdges B i).card = (B i).card.choose 2 := by
      exact (Set.ncard_eq_toFinset_card' (SteinerEdgeBudget.cliqueOn (B i)).edgeSet).symm.trans
        (SteinerEdgeBudget.cliqueOn_count (B i))
    rw [activeProb, sz, uniform i hi, rel]
  rw [all_outcomes B s design H.edgeFinset sub positive active, mass,
    Finset.card_sdiff_of_subset sub, card_edgeFinset_top_eq_card_choose_two]

end PaperBlockThinning

/-! ## Affine examples -/

namespace AffineSteiner

variable (K : Type*) [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]

noncomputable def linePoints (x y : V) : Finset V :=
  Finset.univ.image (fun t : K => AffineMap.lineMap x y t)

theorem mem_linePoints (x y z : V) :
    z ∈ linePoints K x y ↔ z ∈ line[K, x, y] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp [linePoints]

theorem line_card {x y : V} (hxy : x ≠ y) :
    (linePoints K x y).card = Fintype.card K := by
  unfold linePoints
  rw [Finset.card_image_of_injective _ (AffineMap.lineMap_injective K hxy), Finset.card_univ]

variable (V) [Fintype V]

/-- Finsets identify lines generated by different ordered pairs of points. -/
noncomputable def blocks : Finset (Finset V) :=
  Finset.univ.biUnion (fun x : V => (Finset.univ.erase x).image (linePoints K x))

variable {V}

theorem mem_blocks (L : Finset V) :
    L ∈ blocks K V ↔ ∃ x y : V, x ≠ y ∧ linePoints K x y = L := by
  simp [blocks, ne_comm]

theorem block_card {L : Finset V} (h : L ∈ blocks K V) :
    L.card = Fintype.card K := by
  obtain ⟨x,y,hxy,rfl⟩ := (mem_blocks K L).mp h
  exact line_card K hxy

theorem pair_design : SteinerCut.PairDesign id (blocks K V) := by
  intro x y hxy
  refine ⟨linePoints K x y, ?_, ?_⟩
  · exact ⟨(mem_blocks K _).mpr ⟨x,y,hxy,rfl⟩,
      (mem_linePoints K x y x).mpr (left_mem_affineSpan_pair K _ _),
      (mem_linePoints K x y y).mpr (right_mem_affineSpan_pair K _ _)⟩
  · rintro L ⟨hL,hx,hy⟩
    obtain ⟨a,b,hab,rfl⟩ := (mem_blocks K L).mp hL
    have incl : line[K, x, y] ≤ line[K, a, b] := affineSpan_pair_le_of_mem_of_mem
      ((mem_linePoints K a b x).mp hx) ((mem_linePoints K a b y).mp hy)
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact fun z hz => (mem_linePoints K a b z).mpr (incl ((mem_linePoints K x y z).mp hz))
    · rw [line_card K hab, line_card K hxy]

theorem prime_power_design (q d : ℕ) [Fact q.Prime] :
    SteinerCut.PairDesign id (blocks (ZMod q) (Fin d → ZMod q)) ∧
    (∀ L ∈ blocks (ZMod q) (Fin d → ZMod q), L.card = q) ∧
    Fintype.card (Fin d → ZMod q) = q ^ d := by
  refine ⟨pair_design (ZMod q), ?_, ?_⟩
  · intro L hL
    rw [block_card (ZMod q) hL, ZMod.card]
  · simp [ZMod.card]

end AffineSteiner
