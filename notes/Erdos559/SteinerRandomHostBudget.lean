import notes.Erdos559.SteinerHostBudget
import Mathlib.Analysis.SpecificLimits.Basic
import notes.Erdos559.SteinerUpperUniform
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sigma

/-!
# The conditional random host budget

The high-probability edge bound for Definition 5.14 and Lemma 5.15 of
Draganić–Petrova, *Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). Fix first-stage data satisfying the
base-edge and layer-count bounds. Vertices of each layer carry disjoint
fibres of size `C` in the common host. In the second stage every possible
unordered edge of each layer receives its own trial at rate `log n / n`.

`SteinerRandomHostBudget.conditional_failure_le` bounds the mass of host
graphs exceeding `n^(3/2+2δ)` edges by `1/n`, for all sufficiently large
orders, fixed `C ≥ 15` and `0 < δ < 1/2`. The threshold is uniform over the
first-stage data. `conditional_failure_tendsto` applies along any sequence
of fixed stage data whose orders grow and whose bounds hold eventually.
-/

/-!
## Maximum degree in sparse independent-edge layers

This finite estimate is used in the edge-budget argument of Draganić and Petrova,
Lemma 5.15 (https://arxiv.org/abs/2207.05048). Give each unordered potential edge
of a layer its own label and select labels independently at rate `log n / n`.
For a layer with at most `n/C` vertices, `C ≥ 15`, the probability that one fixed
vertex has degree at least `2 log n` is at most `1/n³`. A union bound over at
most `n²` vertex-layer tests gives `1/n`. Different tests may share edge labels.
When the sampling pool contains all labels of a given layer, its marginal is the
usual independent-edge graph; the upper bound also allows omitted labels.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SparseLayerDegree
variable {I : Type*} [DecidableEq I]

theorem log_sixteen : 2 ≤ Real.log (16:ℝ) := by
  have lower := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
  rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, Real.log_pow]
  norm_num at lower ⊢
  linarith

theorem rate_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ Real.log (n:ℝ)/n := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast show 1 ≤ n by omega)) (Nat.cast_nonneg _)

theorem rate_le_one (n : ℕ) (hn : 2 ≤ n) : Real.log (n:ℝ)/n ≤ 1 := by
  have pos : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  apply (div_le_one pos).mpr
  linarith [Real.log_le_sub_one_of_pos pos]

/-- Count any given set of labels of cardinality at most `n/15`. -/
theorem count_tail (pool T : Finset I) (n : ℕ) (hn : 2 ≤ n) (small : 15*T.card ≤ n) :
    eventMass pool (Real.log (n:ℝ)/n) (fun A => 2*Real.log (n:ℝ) ≤ ((A ∩ T).card:ℝ))
      ≤ 1/(n:ℝ)^3 := by
  classical
  let p := Real.log (n:ℝ)/n
  let t := Real.log (16:ℝ)
  let w := fun i => if i ∈ T then (1:ℝ) else 0
  have hp := rate_nonneg n hn
  have hp1 := rate_le_one n hn
  have ht2 : 2 ≤ t := log_sixteen
  have ht : 0 ≤ t := by linarith
  have npos : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  have logpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast show 1 ≤ n by omega)
  have count (A : Finset I) : (∑ i ∈ A,w i) = ((A ∩ T).card:ℝ) := by
    have e : A.filter (· ∈ T) = A ∩ T := by ext; simp
    simp only [w,Finset.sum_boole,e]
  have unit : ∀ i ∈ pool, 0 ≤ w i ∧ w i ≤ 1 := by
    intro i _
    by_cases hi : i ∈ T <;> simp [w,hi]
  have sumBound : 15*(∑ i ∈ pool,w i) ≤ (n:ℝ) := by
    rw [count]
    exact_mod_cast (Nat.mul_le_mul_left 15 (Finset.card_le_card
      (Finset.inter_subset_right : pool ∩ T ⊆ T))).trans small
  have boost : (p*((16:ℝ)-1)) * (∑ i ∈ pool,w i) ≤ Real.log n := calc
    _ = p * (15 * ∑ i ∈ pool,w i) := by ring
    _ ≤ p * n := mul_le_mul_of_nonneg_left sumBound hp
    _ = _ := by dsimp [p]; field_simp
  have same : eventMass pool p (fun A => 2*Real.log (n:ℝ) ≤ ((A ∩ T).card:ℝ)) =
      upperMass pool p w (2*Real.log (n:ℝ)) := by
    rw [← event_upperMass]
    apply congrArg (eventMass pool p)
    funext A
    rw [count]
  change eventMass pool p _ ≤ _
  rw [same]
  have expt : Real.exp t = 16 := Real.exp_log (by norm_num)
  have cost : 2*(2*Real.log (n:ℝ)) ≤ t*(2*Real.log n) :=
    mul_le_mul_of_nonneg_right ht2 (mul_nonneg (by norm_num) logpos)
  calc
    _ ≤ Real.exp (-t*(2*Real.log n)) * ∏ i ∈ pool, (p*Real.exp (t*w i)+(1-p)) :=
      upperMass_le pool w _ hp hp1 ht
    _ ≤ Real.exp (-t*(2*Real.log n)) * Real.exp ((p*(Real.exp t-1))*∑ i ∈ pool,w i) :=
      mul_le_mul_of_nonneg_left (RamseyWeightedChernoff.moment_bound pool w hp hp1 unit t) (Real.exp_pos _).le
    _ ≤ Real.exp (-(3*Real.log n)) := by
      rw [←Real.exp_add,expt,Real.exp_le_exp]
      linarith only [boost,cost]
    _ = _ := by
      rw [show (3:ℝ)*Real.log n = Real.log ((n:ℝ)^3) by rw [Real.log_pow]; norm_num,
        Real.exp_neg, Real.exp_log (pow_pos npos 3), one_div]

/-- The labels in the sampled set encode the edges of a concrete graph. -/
def layer {V : Type*} (label : Sym2 V ↪ I) (selected : Finset I) : SimpleGraph V where
  Adj x y := x ≠ y ∧ label s(x,y) ∈ selected
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [Sym2.eq_swap (a := y) (b := x)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def incident {V : Type*} [Fintype V] (label : Sym2 V ↪ I) (v : V) : Finset I :=
  (Finset.univ.erase v).image fun u => label s(v,u)

theorem incident_card_le {V : Type*} [Fintype V] (label : Sym2 V ↪ I) (v : V) :
    (incident label v).card ≤ Fintype.card V := by
  exact (Finset.card_image_le).trans ((Finset.card_le_card (Finset.erase_subset _ _)).trans_eq Finset.card_univ)

theorem degree_count {V : Type*} [Fintype V] (label : Sym2 V ↪ I) (A : Finset I) (v : V) :
    (layer label A).degree v = (A ∩ incident label v).card := by
  classical
  let f := fun u : V => label s(v,u)
  have inj : Function.Injective f := by
    intro x y h
    rcases Sym2.eq_iff.mp (label.injective h) with ⟨_,eq⟩ | ⟨a,b⟩
    · exact eq
    · exact b.trans a
  have image : ((layer label A).neighborFinset v).image f = A ∩ incident label v := by
    ext e
    constructor
    · intro he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      have adj := ((layer label A).mem_neighborFinset v u).mp hu
      exact Finset.mem_inter.mpr ⟨adj.2, Finset.mem_image.mpr
        ⟨u, Finset.mem_erase.mpr ⟨adj.1.symm, Finset.mem_univ _⟩,rfl⟩⟩
    · intro he
      obtain ⟨ha,hi⟩ := Finset.mem_inter.mp he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨u, ((layer label A).mem_neighborFinset v u).mpr
        ⟨(Finset.mem_erase.mp hu).1.symm,ha⟩, rfl⟩
  rw [←image, Finset.card_image_of_injective _ inj, SimpleGraph.card_neighborFinset_eq_degree]

theorem vertex_tail {V : Type*} [Fintype V] (pool : Finset I) (label : Sym2 V ↪ I) (v : V)
    {n C : ℕ} (hn : 2 ≤ n) (hC : 15 ≤ C) (small : Fintype.card V ≤ n/C) :
    eventMass pool (Real.log (n:ℝ)/n) (fun A => 2*Real.log (n:ℝ) ≤ ((layer label A).degree v:ℝ))
      ≤ 1/(n:ℝ)^3 := by
  have size : 15*(incident label v).card ≤ n := calc
    _ ≤ C*Fintype.card V := Nat.mul_le_mul hC (incident_card_le label v)
    _ ≤ n := by simpa only [Nat.mul_comm C] using (Nat.le_div_iff_mul_le (by omega : 0 < C)).mp small
  simpa only [degree_count] using count_tail pool (incident label v) n hn size

/-- Simultaneous bound for all degree tests. Edges are tagged by their layer when
independent layers are desired; the argument also applies with shared tags. -/
theorem all_vertices {J : Type*} (V : J → Type*) [∀ j, Fintype (V j)]
    (pool : Finset I) (layers : Finset J) (label : ∀ j, Sym2 (V j) ↪ I)
    {n C : ℕ} (hn : 2 ≤ n) (hC : 15 ≤ C) (small : ∀ j ∈ layers, Fintype.card (V j) ≤ n/C)
    (count : ∑ j ∈ layers,Fintype.card (V j) ≤ n^2) :
    eventMass pool (Real.log (n:ℝ)/n) (fun A => ∃ j ∈ layers, ∃ v : V j,
      2*Real.log (n:ℝ) ≤ ((layer (label j) A).degree v:ℝ)) ≤ 1/(n:ℝ) := by
  classical
  let checks := layers.sigma (fun j => (Finset.univ : Finset (V j)))
  let P := fun (jv : Sigma V) A => 2*Real.log (n:ℝ) ≤ ((layer (label jv.1) A).degree jv.2 : ℝ)
  have start : eventMass pool (Real.log (n:ℝ)/n) (fun A => ∃ j ∈ layers, ∃ v : V j,
      2*Real.log (n:ℝ) ≤ ((layer (label j) A).degree v:ℝ)) ≤
      eventMass pool (Real.log (n:ℝ)/n) (fun A => ∃ v ∈ checks, P v A) := by
    apply event_mono pool (rate_nonneg n hn) (rate_le_one n hn)
    rintro A _ ⟨j,hj,v,hv⟩
    exact ⟨⟨j,v⟩,Finset.mem_sigma.mpr ⟨hj,Finset.mem_univ _⟩,hv⟩
  have num : checks.card ≤ n^2 := by simpa only [checks, Finset.card_sigma, Finset.card_univ] using count
  have npos : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  calc
    _ ≤ _ := start
    _ ≤ ∑ v ∈ checks, eventMass pool (Real.log (n:ℝ)/n) (P v) :=
      FiniteBernoulli.union_bound pool (rate_nonneg n hn) (rate_le_one n hn) checks P
    _ ≤ ∑ _v ∈ checks, 1/(n:ℝ)^3 := by
      apply Finset.sum_le_sum
      intro jv hjv
      exact vertex_tail pool (label jv.1) jv.2 hn hC (small jv.1 (Finset.mem_sigma.mp hjv).1)
    _ = (checks.card:ℝ)*(1/(n:ℝ)^3) := by simp
    _ ≤ (n:ℝ)^2*(1/(n:ℝ)^3) := mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)
    _ = _ := by field_simp

theorem maxDegree_tail {J : Type*} (V : J → Type*) [∀ j, Fintype (V j)]
    (pool : Finset I) (layers : Finset J) (label : ∀ j, Sym2 (V j) ↪ I)
    {n C : ℕ} (hn : 2 ≤ n) (hC : 15 ≤ C) (small : ∀ j ∈ layers, Fintype.card (V j) ≤ n/C)
    (count : ∑ j ∈ layers,Fintype.card (V j) ≤ n^2) :
    eventMass pool (Real.log (n:ℝ)/n) (fun A => ∃ j ∈ layers,
      2*Real.log (n:ℝ) ≤ ((layer (label j) A).maxDegree:ℝ)) ≤ 1/(n:ℝ) := by
  classical
  apply le_trans _ (all_vertices V pool layers label hn hC small count)
  apply event_mono pool (rate_nonneg n hn) (rate_le_one n hn)
  rintro A _ ⟨j,hj,large⟩
  cases isEmpty_or_nonempty (V j) with
  | inl emp =>
    let : IsEmpty (V j) := emp
    have pos : 0 < 2*Real.log (n:ℝ) :=
      mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast show 1 < n by omega))
    rw [SimpleGraph.maxDegree_of_subsingleton] at large
    norm_cast at large
    linarith
  | inr nonempty =>
    let : Nonempty (V j) := nonempty
    obtain ⟨v,degree⟩ := (layer (label j) A).exists_maximal_degree_vertex
    exact ⟨j,hj,v, by simpa only [degree] using large⟩

end SparseLayerDegree


namespace SteinerRandomHostBudget

open Filter SparseLayerDegree
open scoped Topology

universe u

/-- A fixed outcome of the first stage of the host construction. Each layer
has its own finite vertex type; its fibre embedding is injective within that
layer. Embeddings for different layers may overlap in the ambient graph. -/
structure Stage (C : ℕ) where
  index : Type u
  vertex : Type u
  vertices : index → Type u
  finiteVertex : Fintype vertex
  finiteLayer : ∀ i, Fintype (vertices i)
  base : SimpleGraph vertex
  layers : Finset index
  embed : ∀ i, vertices i × Fin C ↪ vertex

attribute [instance] Stage.finiteVertex Stage.finiteLayer

variable {C : ℕ}

abbrev order (D : Stage C) := Fintype.card D.vertex

abbrev Tag (D : Stage C) := Σ i, Sym2 (D.vertices i)

def tags (D : Stage C) (i : D.index) : Sym2 (D.vertices i) ↪ Tag D :=
  Function.Embedding.sigmaMk (β := fun j : D.index => Sym2 (D.vertices j)) i

/-- The selected trials are edges of the complete graph in each active layer;
the sigma index separates even coincident endpoints from different layers. -/
noncomputable def pool (D : Stage C) : Finset (Tag D) :=
  D.layers.sigma fun i => (⊤ : SimpleGraph (D.vertices i)).edgeFinset

def sampledHost (D : Stage C) (A : Finset (Tag D)) : SimpleGraph D.vertex :=
  SteinerHostBudget.host C D.base D.layers (fun i => layer (tags D i) A) D.embed

def Valid (D : Stage C) (δ : ℝ) : Prop :=
  (D.base.edgeSet.ncard : ℝ) ≤ (order D : ℝ)^2 * (order D : ℝ)^(δ-1/2) ∧
  (D.layers.card : ℝ) ≤ 2*(order D : ℝ)*(order D : ℝ)^(δ-1/2)/C

noncomputable def failureMass (D : Stage C) (δ : ℝ) : ℝ :=
  eventMass (pool D) (Real.log (order D) / order D)
    (fun A => (order D : ℝ)^(3/2+2*δ : ℝ) < ((sampledHost D A).edgeSet.ncard : ℝ))

theorem layer_order_le (D : Stage C) (hC : 0 < C) (i : D.index) :
    Fintype.card (D.vertices i) ≤ order D / C := by
  apply (Nat.le_div_iff_mul_le hC).mpr
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_embedding (D.embed i)

theorem number_tests (D : Stage C) {δ : ℝ} (hδ : δ < 1/2) (hC : 15 ≤ C)
    (hn : 2 ≤ order D) (valid : Valid D δ) :
    ∑ j ∈ D.layers, Fintype.card (D.vertices j) ≤ (order D)^2 := by
  let n := order D
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ order D by omega)
  have hc : (2:ℝ) ≤ C := by exact_mod_cast (show 2 ≤ C by omega)
  have powLe := Real.rpow_le_one_of_one_le_of_nonpos hn1 (sub_nonpos.mpr hδ.le)
  have sizeReal : (D.layers.card : ℝ) ≤ n := calc
    _ ≤ 2*(n:ℝ)*(n:ℝ)^(δ-1/2)/C := valid.2
    _ ≤ n := by
      apply (div_le_iff₀ (by linarith : 0 < (C:ℝ))).mpr
      calc
        _ ≤ 2*(n:ℝ)*1 := mul_le_mul_of_nonneg_left powLe (by positivity)
        _ = (n:ℝ)*2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have size : D.layers.card ≤ n := by exact_mod_cast sizeReal
  calc
    _ ≤ ∑ _j ∈ D.layers,n := Finset.sum_le_sum fun j _ =>
      (layer_order_le D (by omega) j).trans (Nat.div_le_self _ _)
    _ = D.layers.card * n := by simp
    _ ≤ n*n := Nat.mul_le_mul_right _ size
    _ = _ := (pow_two n).symm

/-- Conditional on these first-stage bounds, the finite second-stage failure
probability is at most `1/n`. The cutoff is independent of the chosen stage. -/
theorem conditional_failure_le (C : ℕ) (hC : 15 ≤ C) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Stage.{u} C, order D = n → Valid D δ →
      failureMass D δ ≤ 1/(n:ℝ) := by
  have hcpos : 0 < C := by omega
  filter_upwards [SteinerHostBudget.lemma515.{u,u,u} C hcpos δ hδ, eventually_ge_atTop (2:ℕ)]
    with n deterministic hn
  intro D orderEq valid
  subst n
  apply le_trans _ (maxDegree_tail D.vertices (pool D) D.layers (tags D) hn hC
    (fun i _ => layer_order_le D hcpos i) (number_tests D hδ' hC hn valid))
  apply event_mono (pool D) (rate_nonneg _ hn) (rate_le_one _ hn)
  intro A _ large
  by_contra! small
  have budget := deterministic D.index D.vertex D.vertices D.base D.layers
    (fun i => layer (tags D i) A) D.embed rfl valid.1 valid.2 (fun j hj => (small j hj).le)
  exact (not_lt_of_ge budget) large

/-- High-probability edge budget along any sequence of fixed first-stage
outcomes for which the two size bounds eventually hold. -/
theorem conditional_failure_tendsto (C : ℕ) (hC : 15 ≤ C) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (D : ℕ → Stage.{u} C) (growing : Tendsto (fun j => order (D j)) atTop atTop)
    (valid : ∀ᶠ j in atTop, Valid (D j) δ) :
    Tendsto (fun j => failureMass (D j) δ) atTop (𝓝 0) := by
  have bound := growing.eventually (conditional_failure_le.{u} C hC δ hδ hδ')
  apply squeeze_zero' _ _ (tendsto_one_div_atTop_nhds_zero_nat.comp growing)
  · filter_upwards [growing.eventually_ge_atTop 2] with j hj
    exact event_nonneg (pool (D j)) (rate_nonneg _ hj) (rate_le_one _ hj) _
  · filter_upwards [bound,valid] with j hb hv
    exact hb (D j) rfl hv

end SteinerRandomHostBudget