import notes.Erdos559.SteinerEquipartition
import Mathlib.Data.Fintype.Pi

/-!
# Uniform sampling of blocks robust under trimming

In the approach to Lemma 5.9 of Draganić and Petrova, *Size-Ramsey numbers of
graphs with maximum degree three* (https://arxiv.org/abs/2207.05048), the
partition and choices of trimmed blocks may depend on the sampled graph.

Fix a finite Steiner pair design with `b` blocks of size `C`. For an admissible
partition with `t` cells, call a block exceptional if **some** allowed trim
fails to meet at least `(1-β)t` cells in at least `C/(200t)` vertices each.
The exceptional set is fixed before any sampling and has at most `βb` members.
For a specified family of `M` admissible partitions, support blocks selected
independently at rate `p` satisfy the following bound:

`SteinerRobustSampling.adaptive_failure_le` shows that the mass of outcomes for
which some partition and some admissible, sample-dependent trimming make at
least `2pβb` sampled blocks fail is at most `M * exp(-pβb/6)`.
`SteinerRobustSampling.adaptive_failure_le_exp` bounds this by `exp(-n)` when
`M ≤ T^n` and `pβb ≥ 6n(log T + 1)`. These are statements about spread over
cells. No monochromatic subgraph or regularity conclusion is assumed.

The cell hypotheses allow partitions of different sizes. Each supplied cell
family is nonempty and pairwise disjoint, and each cell has at least `n/(2t)`
vertices. Exhaustiveness is unnecessary for the estimate.
-/

open scoped BigOperators Classical
open FiniteBernoulli

namespace SteinerEquipartition
open Finset SteinerCut
open scoped Classical

/-- Independent choices of trimmings can be chosen adversarially at every bad index. -/
theorem many_uniformly_good {I X : Type*} (s : Finset I) (a : ℝ)
    (allowed good : I → X → Prop) (d : I → X) (hd : ∀ i ∈ s, allowed i (d i))
    (each : ∀ f : I → X, (∀ i ∈ s, allowed i (f i)) →
      ∃ T ⊆ s, a ≤ (T.card:ℝ) ∧ ∀ i ∈ T, good i (f i)) :
    ∃ T ⊆ s, a ≤ (T.card:ℝ) ∧ ∀ i ∈ T, ∀ x, allowed i x → good i x := by
  classical
  let bad := fun i => ∃ x, allowed i x ∧ ¬good i x
  let f := fun i => if h : bad i then Classical.choose h else d i
  have admissible : ∀ i ∈ s, allowed i (f i) := by
    intro i hi
    by_cases h : bad i
    · simpa only [f, dif_pos h] using (Classical.choose_spec h).1
    · simpa only [f, dif_neg h] using hd i hi
  obtain ⟨T,sub,card,hgood⟩ := each f admissible
  refine ⟨T,sub,card,?_⟩
  intro i hi x hx
  by_contra notgood
  have hb : bad i := ⟨x,hx,notgood⟩
  have contradiction := (Classical.choose_spec hb).2
  apply contradiction
  simpa only [f,dif_pos hb] using hgood i hi

theorem robust_blocks {I V J : Type*} [Fintype V]
    (B : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (cells : Finset J) (W : J → Finset V) (disj : (cells : Set J).PairwiseDisjoint W)
    {C : ℕ} (hC : 2 ≤ C) (hn : C ≤ Fintype.card V) (uniform : ∀ i ∈ blocks, (B i).card = C)
    (ht : 0 < cells.card) (balanced : ∀ j ∈ cells, (Fintype.card V:ℝ) ≤ 2*cells.card*(W j).card)
    {β ρ : ℝ} (hβ : 0 < β) (parameters : 16*(cells.card:ℝ) ≤ β^2*C)
    (ρpos : 0 ≤ ρ) (smallρ : ρ ≤ β/16) :
    ∃ T ⊆ blocks, (1-β)*(blocks.card:ℝ) ≤ T.card ∧
      ∀ i ∈ T, ∀ R ⊆ B i, (((B i)\R).card:ℝ) ≤ ρ*C →
        (1-β)*(cells.card:ℝ) ≤ ((cells.filter fun j =>
          (C:ℝ)/(200*(cells.card:ℝ)) ≤ ((R ∩ W j).card:ℝ)).card:ℝ) := by
  classical
  let ok (i : I) (R : Finset V) := R ⊆ B i ∧ (((B i)\R).card:ℝ) ≤ ρ*C
  let good (_ : I) (R : Finset V) := (1-β)*(cells.card:ℝ) ≤ ((cells.filter fun j =>
    (C:ℝ)/(200*(cells.card:ℝ)) ≤ ((R ∩ W j).card:ℝ)).card:ℝ)
  have baseline (i) (_ : i ∈ blocks) : ok i (B i) := by
    exact ⟨Finset.Subset.rfl,by simpa using mul_nonneg ρpos (Nat.cast_nonneg C)⟩
  have every (f : I → Finset V) (h : ∀ i ∈ blocks, ok i (f i)) :
      ∃ T ⊆ blocks, (1-β)*(blocks.card:ℝ) ≤ T.card ∧ ∀ i ∈ T, good i (f i) := by
    exact spread B f blocks design cells W disj hC hn uniform ht balanced hβ parameters smallρ
      (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)
  obtain ⟨T,sub,card,strong⟩ := many_uniformly_good blocks ((1-β)*blocks.card) ok good B baseline every
  exact ⟨T,sub,card,fun i hi R hr hdel => strong i hi R ⟨hr,hdel⟩⟩

end SteinerEquipartition

/-! ## Sampling fixed exceptional sets -/

open scoped BigOperators Classical
open FiniteBernoulli

namespace BadBlockFamily

/-- The sample mean is bounded by `p*K`; its exact value may be smaller. -/
theorem upperMass_double_of_cap {I : Type*} [DecidableEq I] (s : Finset I) (w : I → ℝ)
    {p K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (unit : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (cap : ∑ i ∈ s,w i ≤ K) :
    upperMass s p w (2*p*K) ≤ Real.exp (-(p*K)/6) := by
  let t := Real.log (3/2)
  have ht : 0 ≤ t := Real.log_nonneg (by norm_num)
  have expt : Real.exp t = 3/2 := Real.exp_log (by norm_num)
  have gap : (1:ℝ)/6 ≤ 2*t-1/2 := by
    simpa only [one_pow, show (1:ℝ)+1 = 2 by norm_num, show (1:ℝ)+1/2 = 3/2 by norm_num, t] using
      (RamseyWeightedChernoff.tilt_gap (g := 1) (by norm_num) (by norm_num))
  have hK : 0 ≤ K := (Finset.sum_nonneg (fun i hi => (unit i hi).1)).trans cap
  calc
    _ ≤ Real.exp (-t*(2*p*K)) * ∏ i ∈ s,(p*Real.exp (t*w i)+(1-p)) :=
      upperMass_le s w _ hp hp1 ht
    _ ≤ Real.exp (-t*(2*p*K)) * Real.exp ((p*(Real.exp t-1))*∑ i ∈ s,w i) :=
      mul_le_mul_of_nonneg_left (RamseyWeightedChernoff.moment_bound s w hp hp1 unit t) (Real.exp_pos _).le
    _ ≤ Real.exp (-t*(2*p*K)) * Real.exp ((p*(Real.exp t-1))*K) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cap _)
      rw [expt]
      exact mul_nonneg hp (by norm_num)
    _ = Real.exp (-(p*K)*(2*t-1/2)) := by rw [←Real.exp_add,expt]; congr 1; ring
    _ ≤ Real.exp (-(p*K)*(1/6)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left gap (neg_nonpos.mpr (mul_nonneg hp hK)))
    _ = _ := by congr 1; ring

theorem one_bad_set {I : Type*} [DecidableEq I] (s T : Finset I) (sub : T ⊆ s)
    {p β : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (size : (T.card:ℝ) ≤ β*s.card) :
    eventMass s p (fun A => 2*p*β*s.card ≤ ((A ∩ T).card:ℝ)) ≤
      Real.exp (-(p*β*s.card)/6) := by
  classical
  let w := fun i => if i ∈ T then (1:ℝ) else 0
  have count (A : Finset I) : (∑ i ∈ A,w i) = ((A ∩ T).card : ℝ) := by
    have hfilter : A.filter (· ∈ T) = A ∩ T := by ext; simp
    simp only [w, Finset.sum_boole, hfilter]
  have unit : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 := by
    intro i _
    by_cases hi : i ∈ T <;> simp [w,hi]
  have cap : (∑ i ∈ s,w i) ≤ β*s.card := by
    rw [count, Finset.inter_eq_right.mpr sub]
    exact size
  have same : eventMass s p (fun A => 2*p*β*s.card ≤ ((A ∩ T).card:ℝ)) =
      upperMass s p w (2*p*(β*s.card)) := by
    rw [←event_upperMass]
    apply congrArg (eventMass s p)
    funext A
    rw [count, ←mul_assoc]
  rw [same]
  simpa only [mul_assoc] using upperMass_double_of_cap s w hp hp1 unit cap

theorem bad_family {I J : Type*} [DecidableEq I] (s : Finset I) (family : Finset J)
    (T : J → Finset I) {p β : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sub : ∀ j ∈ family, T j ⊆ s) (size : ∀ j ∈ family, ((T j).card:ℝ) ≤ β*s.card) :
    eventMass s p (fun A => ∃ j ∈ family, 2*p*β*s.card ≤ ((A ∩ T j).card:ℝ)) ≤
      (family.card:ℝ)*Real.exp (-(p*β*s.card)/6) := by
  let P := fun j A => 2*p*β*s.card ≤ (((A : Finset I) ∩ T j).card:ℝ)
  calc
    _ ≤ ∑ j ∈ family, eventMass s p (P j) := union_bound s hp hp1 family P
    _ ≤ ∑ _j ∈ family, Real.exp (-(p*β*s.card)/6) :=
      Finset.sum_le_sum (fun j hj => one_bad_set s (T j) (sub j hj) hp hp1 (size j hj))
    _ = _ := by simp

/-- There are exactly `t^|V|` labellings of the vertices by `Fin t`. -/
theorem all_colourings {I V : Type*} [DecidableEq I] [Fintype V] (s : Finset I) (t : ℕ)
    (T : (V → Fin t) → Finset I) {p β : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sub : ∀ c, T c ⊆ s) (size : ∀ c, ((T c).card:ℝ) ≤ β*s.card) :
    eventMass s p (fun A => ∃ c : V → Fin t, 2*p*β*s.card ≤ ((A ∩ T c).card:ℝ)) ≤
      (t:ℝ)^Fintype.card V * Real.exp (-(p*β*s.card)/6) := by
  classical
  simpa only [Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow] using bad_family s Finset.univ T hp hp1 (fun c _ => sub c) (fun c _ => size c)

end BadBlockFamily

/-! ## Simultaneous control of adaptive trimmings -/

namespace SteinerRobustSampling

open FiniteBernoulli SteinerCut

/-- The deterministic hypotheses on a labelled family of vertex cells. -/
structure AdmissibleParts (V J : Type*) [Fintype V] (C : ℕ) (β : ℝ) where
  cells : Finset J
  part : J → Finset V
  disjoint : (cells : Set J).PairwiseDisjoint part
  positive : 0 < cells.card
  balanced : ∀ j ∈ cells, (Fintype.card V:ℝ) ≤ 2*cells.card*(part j).card
  parameters : 16*(cells.card:ℝ) ≤ β^2*C

variable {I V J K : Type*} [Fintype V] {C : ℕ} {β : ℝ}

/-- A trimmed block meets the required number of cells in the required number of vertices. -/
def GoodTrim (P : AdmissibleParts V J C β) (R : Finset V) : Prop :=
  (1-β)*(P.cells.card:ℝ) ≤ ((P.cells.filter fun j =>
    (C:ℝ)/(200*(P.cells.card:ℝ)) ≤ ((R ∩ P.part j).card:ℝ)).card:ℝ)

/-- A block belongs to this deterministic set exactly when an allowed trim can spoil it. -/
noncomputable def exceptional (B : I → Finset V) (blocks : Finset I)
    (P : AdmissibleParts V J C β) (ρ : ℝ) : Finset I := by
  classical
  exact blocks.filter fun i => ∃ R ⊆ B i, (((B i) \ R).card:ℝ) ≤ ρ*C ∧ ¬ GoodTrim P R

theorem exceptional_size (B : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (P : AdmissibleParts V J C β) (hC : 2 ≤ C) (hn : C ≤ Fintype.card V)
    (uniform : ∀ i ∈ blocks, (B i).card = C) (hβ : β ∈ Set.Ioc (0:ℝ) 1)
    {ρ : ℝ} (ρpos : 0 ≤ ρ) (ρsmall : ρ ≤ β/16) :
    ((exceptional B blocks P ρ).card:ℝ) ≤ β*blocks.card := by
  classical
  obtain ⟨T,hT,big,all⟩ := SteinerEquipartition.robust_blocks B blocks design P.cells
    P.part P.disjoint hC hn uniform P.positive P.balanced hβ.1 P.parameters ρpos ρsmall
  have outside : exceptional B blocks P ρ ⊆ blocks \ T := by
    intro i hi
    obtain ⟨inblocks,R,sub,del,bad⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨inblocks,fun ht => bad (all i ht R sub del)⟩
  have bound : ((exceptional B blocks P ρ).card:ℝ) ≤ ((blocks \ T).card:ℝ) := by
    exact_mod_cast Finset.card_le_card outside
  have partition : ((blocks \ T).card:ℝ) + T.card = blocks.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hT
  nlinarith only [bound,partition,big]

/-- Any bad sampled block for an adaptive trimming belongs to the fixed exceptional set. -/
theorem sampled_bad_subset [DecidableEq I] (B : I → Finset V) (blocks A : Finset I)
    (P : AdmissibleParts V J C β) (ρ : ℝ) (hA : A ⊆ blocks) (f : I → Finset V)
    (admissible : ∀ i ∈ A, f i ⊆ B i ∧ (((B i) \ f i).card:ℝ) ≤ ρ*C) :
    (A.filter fun i => ¬GoodTrim P (f i)) ⊆ A ∩ exceptional B blocks P ρ := by
  classical
  intro i hi
  obtain ⟨hiA,bad⟩ := Finset.mem_filter.mp hi
  have ok := admissible i hiA
  exact Finset.mem_inter.mpr ⟨hiA, Finset.mem_filter.mpr ⟨hA hiA, f i, ok.1, ok.2, bad⟩⟩

variable {L : K → Type*}

theorem fixed_exceptional_failure_le [DecidableEq I] (B : I → Finset V) (blocks : Finset I)
    (design : PairDesign B blocks) (family : Finset K) (parts : ∀ a, AdmissibleParts V (L a) C β)
    (hC : 2 ≤ C) (hn : C ≤ Fintype.card V) (uniform : ∀ i ∈ blocks, (B i).card = C)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) {ρ p : ℝ} (ρpos : 0 ≤ ρ) (ρsmall : ρ ≤ β/16)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    eventMass blocks p (fun A => ∃ a ∈ family,
      2*p*β*blocks.card ≤ ((A ∩ exceptional B blocks (parts a) ρ).card:ℝ)) ≤
      (family.card:ℝ)*Real.exp (-(p*β*blocks.card)/6) := by
  apply BadBlockFamily.bad_family blocks family (fun a => exceptional B blocks (parts a) ρ) hp hp1
  · exact fun _ _ => Finset.filter_subset ..
  · exact fun a _ => exceptional_size B blocks design (parts a) hC hn uniform hβ ρpos ρsmall

/-- A selection admits at least the stated number of bad blocks for one partition and one trim.
Both choices may be made after observing the selection. -/
def AdaptiveFailure (B : I → Finset V) (blocks : Finset I) (family : Finset K)
    (parts : ∀ a, AdmissibleParts V (L a) C β) (ρ p : ℝ) (A : Finset I) : Prop :=
  ∃ a ∈ family, ∃ f : I → Finset V,
    (∀ i ∈ A, f i ⊆ B i ∧ (((B i) \ f i).card:ℝ) ≤ ρ*C) ∧
    2*p*β*blocks.card ≤ ((A.filter fun i => ¬GoodTrim (parts a) (f i)).card:ℝ)

theorem adaptive_failure_le [DecidableEq I] (B : I → Finset V) (blocks : Finset I)
    (design : PairDesign B blocks) (family : Finset K) (parts : ∀ a, AdmissibleParts V (L a) C β)
    (hC : 2 ≤ C) (hn : C ≤ Fintype.card V) (uniform : ∀ i ∈ blocks, (B i).card = C)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) {ρ p : ℝ} (ρpos : 0 ≤ ρ) (ρsmall : ρ ≤ β/16)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    eventMass blocks p (AdaptiveFailure B blocks family parts ρ p) ≤
      (family.card:ℝ)*Real.exp (-(p*β*blocks.card)/6) := by
  apply le_trans _ (fixed_exceptional_failure_le B blocks design family parts hC hn uniform hβ ρpos ρsmall hp hp1)
  apply event_mono blocks hp hp1
  rintro A hA ⟨a,ha,f,ok,bad⟩
  refine ⟨a,ha,bad.trans ?_⟩
  exact_mod_cast Finset.card_le_card (sampled_bad_subset B blocks A (parts a) ρ hA f ok)

theorem exp_decay (M T n : ℕ) {x : ℝ} (hT : 1 ≤ T) (count : M ≤ T^n)
    (threshold : 6*(n:ℝ)*(Real.log (T:ℝ)+1) ≤ x) :
    (M:ℝ)*Real.exp (-x/6) ≤ Real.exp (-(n:ℝ)) := by
  have tp : 0 < (T:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hT
  have power : (T:ℝ)^n = Real.exp ((n:ℝ)*Real.log T) := by
    rw [Real.exp_nat_mul, Real.exp_log tp]
  calc
    _ ≤ (T:ℝ)^n * Real.exp (-x/6) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_pos _).le
    _ ≤ _ := by rw [power, ←Real.exp_add, Real.exp_le_exp]; linarith only [threshold]

theorem adaptive_failure_le_exp [DecidableEq I] (B : I → Finset V) (blocks : Finset I)
    (design : PairDesign B blocks) (family : Finset K) (parts : ∀ a, AdmissibleParts V (L a) C β)
    (hC : 2 ≤ C) (hn : C ≤ Fintype.card V) (uniform : ∀ i ∈ blocks, (B i).card = C)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) {ρ p : ℝ} (ρpos : 0 ≤ ρ) (ρsmall : ρ ≤ β/16)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) (hT : 1 ≤ T)
    (count : family.card ≤ T^(Fintype.card V))
    (threshold : 6*(Fintype.card V:ℝ)*(Real.log (T:ℝ)+1) ≤ p*β*blocks.card) :
    eventMass blocks p (AdaptiveFailure B blocks family parts ρ p) ≤ Real.exp (-(Fintype.card V:ℝ)) :=
  (adaptive_failure_le B blocks design family parts hC hn uniform hβ ρpos ρsmall hp hp1).trans
    (exp_decay family.card T (Fintype.card V) hT count threshold)

end SteinerRobustSampling
