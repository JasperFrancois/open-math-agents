import notes.Erdos559.SteinerEquipartition
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Block degrees in a sampled Steiner pair design

For the matching step of Draganić and Petrova, Lemma 5.13
(https://arxiv.org/abs/2207.05048), choose each block of a uniform pair design
independently with probability `p`. In a design with `n` vertices and block size
`C ≥ 2`, every vertex has `r = (n-1)/(C-1)` incident blocks and hence a binomial
sampled degree with parameters `r,p`. Every pair of distinct vertices has
codegree at most one for every selection.

The probability that some degree lies strictly outside the interval
`[(1-γ)pr,(1+γ)pr]` is at most `2*n*exp(-γ²pr/6)`. This is at most `2/n` if
`γ²pr ≥ 12*log n`. These bounds provide the degree and codegree inputs for
the matching argument.
-/

open Finset
open scoped BigOperators Classical Topology
open FiniteBernoulli

namespace BernoulliRestriction
variable {I : Type*} [DecidableEq I]

/-- Adding a trial ignored by the event leaves its probability unchanged. -/
theorem add_outside (s T : Finset I) {x : I} (hx : x ∉ s) (hxT : x ∉ T)
    (p : ℝ) (P : Finset I → Prop) :
    eventMass (insert x s) p (fun A => P (A ∩ T)) = eventMass s p (fun A => P (A ∩ T)) := by
  classical
  unfold eventMass
  rw [Finset.sum_powerset_insert hx, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
  have d₀ : insert x s \ A = insert x (s \ A) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_insert]
    by_cases hi : i = x <;> aesop
  have d₁ : insert x s \ insert x A = s \ A := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_insert]
    by_cases hi : i = x <;> aesop
  have iv : insert x A ∩ T = A ∩ T := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_insert]
    by_cases hi : i = x <;> aesop
  dsimp only
  simp only [iv]
  by_cases good : P (A ∩ T)
  · simp only [if_pos good, mass, d₀, d₁, Finset.card_insert_of_notMem hxA,
      Finset.card_insert_of_notMem (show x ∉ s \ A from fun h => hx (Finset.mem_sdiff.mp h).1),
      pow_succ]
    ring
  · simp [good]

theorem restrict_event (s T : Finset I) (sub : T ⊆ s) (p : ℝ) (P : Finset I → Prop) :
    eventMass s p (fun A => P (A ∩ T)) = eventMass T p P := by
  classical
  have extra (D : Finset I) (dis : Disjoint D T) :
      eventMass (D ∪ T) p (fun A => P (A ∩ T)) = eventMass T p (fun A => P (A ∩ T)) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert x D hx ih =>
      have hT : x ∉ T := fun h => Finset.disjoint_left.mp dis (Finset.mem_insert_self ..) h
      have subD : Disjoint D T := dis.mono_left (Finset.subset_insert x D)
      rw [Finset.insert_union, add_outside (D ∪ T) T (by simp [hx,hT]) hT]
      exact ih subD
  have h := extra (s \ T) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset sub] at h
  exact h.trans (by
    unfold eventMass
    refine Finset.sum_congr rfl (fun A hA => ?_)
    simp only [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA)])

theorem binomial_mass (s T : Finset I) (sub : T ⊆ s) (p : ℝ) (j : ℕ) :
    eventMass s p (fun A => (A ∩ T).card = j) =
      (T.card.choose j : ℝ) * p^j * (1-p)^(T.card-j) := by
  classical
  rw [restrict_event s T sub p (fun A => A.card = j)]
  have reduced : eventMass T p (fun A => A.card = j) =
      ∑ A ∈ T.powerset.filter (fun A => A.card = j),mass T A p := by
    unfold eventMass
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    by_cases h : A.card = j <;> simp [h]
  rw [reduced]
  have parts : T.powerset.filter (fun A => A.card = j) = T.powersetCard j := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powerset]
  rw [parts]
  calc
    _ = ∑ _A ∈ T.powersetCard j, (p^j * (1-p)^(T.card-j)) := by
      apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨subA,sz⟩ := Finset.mem_powersetCard.mp hA
      rw [mass, Finset.card_sdiff_of_subset subA, sz]
    _ = _ := by simp [mul_assoc]

end BernoulliRestriction

namespace SteinerDegreeConcentration
open SteinerCut SteinerVariance RamseyWeightedChernoff
variable {I V : Type*} [DecidableEq I] [Fintype V]

noncomputable def through (B : I → Finset V) (s : Finset I) (v : V) : Finset I :=
  s.filter fun i => v ∈ B i

abbrev replication (n C : ℕ) : ℕ := (n-1)/(C-1)

omit [DecidableEq I] in
theorem through_card (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2 ≤ C) (uniform : ∀ i ∈ s, (B i).card = C) (v : V) :
    (through B s v).card = replication (Fintype.card V) C := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h := singleton_balance B s design uniform v
  simp_rw [singleton_hits] at h
  simp only [Finset.sum_boole] at h
  have hreal : ((through B s v).card:ℝ) * ((C-1:ℕ):ℝ) = ((Fintype.card V-1:ℕ):ℝ) := by
    simpa only [through, Nat.cast_sub hn, Nat.cast_sub (show 1 ≤ C by omega), Nat.cast_one] using h
  have hnat : (through B s v).card * (C-1) = Fintype.card V - 1 := by exact_mod_cast hreal
  rw [replication,←hnat,Nat.mul_div_cancel _ (by omega : 0 < C-1)]

omit [Fintype V] in
/-- On the support of the sample law, block degree is the intersection count with a fixed set. -/
theorem degree_event_as_count (B : I → Finset V) (s : Finset I) (v : V) (p : ℝ) (P : ℕ → Prop) :
    eventMass s p (fun A => P (through B A v).card) =
    eventMass s p (fun A => P (A ∩ through B s v).card) := by
  classical
  unfold eventMass
  apply Finset.sum_congr rfl
  intro A hA
  have sub := Finset.mem_powerset.mp hA
  have eq : through B A v = A ∩ through B s v := by
    ext i
    simp only [through, Finset.mem_filter,Finset.mem_inter]
    aesop
  by_cases value : P (A ∩ through B s v).card <;> simp [eq,value]

/-- The degree distribution is binomial, including probability zero above its support. -/
theorem degree_law (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2 ≤ C) (uniform : ∀ i ∈ s, (B i).card = C) (v : V) (p : ℝ) (j : ℕ) :
    let r := replication (Fintype.card V) C
    eventMass s p (fun A => (through B A v).card = j) =
      (r.choose j : ℝ)*p^j*(1-p)^(r-j) := by
  dsimp only
  rw [degree_event_as_count B s v p (· = j),
    BernoulliRestriction.binomial_mass s (through B s v) (Finset.filter_subset ..),
    through_card B s design hC uniform v]

omit [DecidableEq I] [Fintype V] in
theorem codegree_le_one (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) {x y : V} (ne : x ≠ y) :
    (A.filter fun i => x ∈ B i ∧ y ∈ B i).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨ai,xi,yi⟩ := Finset.mem_filter.mp hi
  obtain ⟨aj,xj,yj⟩ := Finset.mem_filter.mp hj
  exact (design x y ne).unique ⟨sub ai,xi,yi⟩ ⟨sub aj,xj,yj⟩


/-- Failure of the closed multiplicative interval around the expected sampled degree. -/
def Irregular (d r : ℕ) (p γ : ℝ) : Prop :=
  (d:ℝ) < (1-γ)*p*r ∨ (1+γ)*p*r < (d:ℝ)

omit [Fintype V] in
theorem count_tail (T : Finset I) {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    eventMass T p (fun A => Irregular A.card T.card p γ) ≤
      2 * Real.exp (-(γ^2*p*T.card)/6) := by
  classical
  let Low := fun A : Finset I => (A.card:ℝ) ≤ (1-γ)*p*T.card
  let High := fun A : Finset I => (1+γ)*p*T.card ≤ (A.card:ℝ)
  have fit : ∀ _i ∈ T, 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 := by simp
  have high : eventMass T p High ≤ Real.exp (-(γ^2*p*T.card)/6) := by
    have h := bernoulli_upper_tail T (fun _ => (1:ℝ)) hp hp1 hγ hγ1 (by norm_num : 0 < (1:ℝ)) fit
    rw [←event_upperMass] at h
    simpa [High] using h
  have low : eventMass T p Low ≤ Real.exp (-(γ^2*p*T.card)/6) := by
    have h := bernoulli_lower_tail T (fun _ => (1:ℝ)) hp hp1 hγ hγ1 (by norm_num : 0 < (1:ℝ)) fit
    have h' : eventMass T p Low ≤ Real.exp (-(γ^2*p*T.card)/4) := by simpa [Low] using h
    apply h'.trans (Real.exp_le_exp.mpr ?_)
    have num : 0 ≤ γ^2*p*(T.card:ℝ) := by positivity
    linarith only [num]
  have both : eventMass T p (fun A => Irregular A.card T.card p γ) ≤
      eventMass T p (fun A => Low A ∨ High A) := by
    apply event_mono T hp hp1
    rintro A _ (lo | hi)
    · exact Or.inl lo.le
    · exact Or.inr hi.le
  calc
    _ ≤ _ := both
    _ ≤ _ := event_or_le T hp hp1 Low High
    _ ≤ _ := add_le_add low high
    _ = _ := by ring

theorem vertex_tail (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2 ≤ C) (uniform : ∀ i ∈ s, (B i).card = C) (v : V)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let r := replication (Fintype.card V) C
    eventMass s p (fun A => Irregular (through B A v).card r p γ) ≤
      2*Real.exp (-(γ^2*p*r)/6) := by
  dsimp only
  let r := replication (Fintype.card V) C
  rw [degree_event_as_count B s v p (fun d => Irregular d r p γ),
    BernoulliRestriction.restrict_event s (through B s v) (Finset.filter_subset ..) p
      (fun A => Irregular A.card r p γ)]
  simpa only [through_card B s design hC uniform v, r] using count_tail (through B s v) hp hp1 hγ hγ1

noncomputable def failureMass (B : I → Finset V) (s : Finset I) (C : ℕ) (p γ : ℝ) : ℝ :=
  eventMass s p (fun A => ∃ v : V, Irregular (through B A v).card (replication (Fintype.card V) C) p γ)

theorem failure_mass_le (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2 ≤ C) (uniform : ∀ i ∈ s, (B i).card = C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let r := replication (Fintype.card V) C
    failureMass B s C p γ ≤ 2*(Fintype.card V:ℝ)*Real.exp (-(γ^2*p*r)/6) := by
  classical
  dsimp only
  let r := replication (Fintype.card V) C
  let P := fun v A => Irregular (through B A v).card r p γ
  have first : failureMass B s C p γ ≤ ∑ v : V, eventMass s p (P v) := by
    simpa only [Finset.mem_univ, true_and, failureMass, P, r] using
      FiniteBernoulli.union_bound s hp hp1 (Finset.univ : Finset V) P
  calc
    _ ≤ _ := first
    _ ≤ ∑ _v : V, 2*Real.exp (-(γ^2*p*r)/6) :=
      Finset.sum_le_sum (fun v _ => vertex_tail B s design hC uniform v hp hp1 hγ hγ1)
    _ = _ := by simp [r]; ring

theorem failure_mass_le_inv (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2 ≤ C) (uniform : ∀ i ∈ s, (B i).card = C) (hn : 0 < Fintype.card V)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (threshold : 12*Real.log (Fintype.card V:ℝ) ≤ γ^2*p*(replication (Fintype.card V) C:ℝ)) :
    failureMass B s C p γ ≤ 2/(Fintype.card V:ℝ) := by
  let n : ℝ := Fintype.card V
  let r := replication (Fintype.card V) C
  have np : 0 < n := by dsimp [n]; exact_mod_cast hn
  have exponent : -(γ^2*p*(r:ℝ))/6 ≤ -(2*Real.log n) := by
    dsimp [n,r]
    linarith only [threshold]
  have log_sq : 2*Real.log n = Real.log (n^2) := by rw [Real.log_pow]; norm_num
  calc
    _ ≤ _ := failure_mass_le B s design hC uniform hp hp1 hγ hγ1
    _ ≤ 2*n*Real.exp (-(2*Real.log n)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by positivity)
    _ = _ := by rw [log_sq, Real.exp_neg, Real.exp_log (pow_pos np 2)]; change 2*n*(n^2)⁻¹ = 2/n; field_simp

open Filter
open scoped Topology

theorem degree_concentration_whp {I V : ℕ → Type*} [∀ j, DecidableEq (I j)] [∀ j, Fintype (V j)]
    (B : ∀ j, I j → Finset (V j)) (s : ∀ j, Finset (I j))
    (design : ∀ j, PairDesign (B j) (s j)) {C : ℕ} (hC : 2 ≤ C)
    (uniform : ∀ j i, i ∈ s j → (B j i).card = C)
    (p γ : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hγ : ∀ j, 0 ≤ γ j) (hγ1 : ∀ j, γ j ≤ 1)
    (grow : Tendsto (fun j => Fintype.card (V j)) atTop atTop)
    (threshold : ∀ᶠ j in atTop, 12*Real.log (Fintype.card (V j):ℝ) ≤
      (γ j)^2*(p j)*(replication (Fintype.card (V j)) C:ℝ)) :
    Tendsto (fun j => failureMass (B j) (s j) C (p j) (γ j)) atTop (𝓝 0) := by
  have decay := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow
  have twice : Tendsto (fun j => (2:ℝ)/(Fintype.card (V j):ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2:ℝ))).mul decay
  apply squeeze_zero' (Eventually.of_forall fun j => event_nonneg _ (hp j) (hp1 j) _) _ twice
  filter_upwards [threshold, grow.eventually_ge_atTop 1] with j ht hn
  exact failure_mass_le_inv (B j) (s j) (design j) hC (uniform j) hn (hp j) (hp1 j) (hγ j) (hγ1 j) ht

end SteinerDegreeConcentration
