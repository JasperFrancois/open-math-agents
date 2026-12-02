import notes.Erdos559.SteinerLayerConditionalLaw
import notes.Erdos559.SteinerConditionalPieces
import notes.Erdos559.SteinerConditioning
import notes.Erdos559.SteinerReserveCoupling
import notes.Erdos559.SteinerLayerRegularityTransfer

/-!
# Choosing a dense activation before the colouring

A single dense activation has small conditional probability of an ambient
failure. After fixing a colouring of that activation, its own conditional
transfer bound supplies a sparse exposure satisfying both requirements.
-/

open Finset SimpleGraph FiniteBernoulli BlockThinning
open scoped Classical BigOperators

namespace SteinerColourDependentSelection

variable {J E : Type*}

noncomputable def activated (cells : Finset J) (part : J → Finset E) (D : Finset E) : Finset J :=
  cells.filter fun j => (D ∩ part j).Nonempty

@[simp] theorem mem_activated {cells : Finset J} {part : J → Finset E} {D : Finset E} {j : J} :
    j ∈ activated cells part D ↔ j ∈ cells ∧ (D ∩ part j).Nonempty := Finset.mem_filter

private theorem pool_mono {A cells : Finset J} (sub : A ⊆ cells) (part : J → Finset E) :
    A.biUnion part ⊆ cells.biUnion part :=
  Finset.biUnion_subset.mpr fun _ hj => Finset.subset_biUnion_of_mem part (sub hj)

theorem covered_by_activated (cells : Finset J) (part : J → Finset E) {D : Finset E}
    (inside : D ⊆ cells.biUnion part) :
    D ⊆ (activated cells part D).biUnion part := by
  intro e he
  obtain ⟨j,hj,hpart⟩ := Finset.mem_biUnion.mp (inside he)
  exact Finset.mem_biUnion.mpr ⟨j,mem_activated.mpr
    ⟨hj,⟨e,Finset.mem_inter.mpr ⟨he,hpart⟩⟩⟩,hpart⟩

private theorem activated_subset {cells A : Finset J} {part : J → Finset E}
    (disj : (cells : Set J).PairwiseDisjoint part) (sub : A ⊆ cells)
    {D : Finset E} (inside : D ⊆ A.biUnion part) :
    activated cells part D ⊆ A := by
  intro j hj
  obtain ⟨hjCells,e,he⟩ := mem_activated.mp hj
  obtain ⟨inD,inJ⟩ := Finset.mem_inter.mp he
  obtain ⟨i,hi,inI⟩ := Finset.mem_biUnion.mp (inside inD)
  by_cases eq : j = i
  · exact eq.symm ▸ hi
  · exact (Finset.disjoint_left.mp (disj hjCells (sub hi) eq) inJ inI).elim

private theorem outcome_zero_of_ne {cells A : Finset J} {part : J → Finset E}
    (disj : (cells : Set J).PairwiseDisjoint part) (sub : A ⊆ cells)
    {D : Finset E} (inside : D ⊆ A.biUnion part)
    (different : activated cells part D ≠ A) (q : ℝ) :
    SteinerConditionalPieces.outcomeMass part A q D = 0 := by
  have actSub := activated_subset disj sub inside
  have noSub : ¬ A ⊆ activated cells part D :=
    fun other => different (Finset.Subset.antisymm actSub other)
  obtain ⟨j,hj,absent⟩ := Finset.not_subset.mp noSub
  have empty : D ∩ part j = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro ne
    exact absent (mem_activated.mpr ⟨sub hj,ne⟩)
  unfold SteinerConditionalPieces.outcomeMass
  exact Finset.prod_eq_zero hj (by simp [empty,condMass])

private theorem fiber_weight (cells A : Finset J) (part : J → Finset E)
    (disj : (cells : Set J).PairwiseDisjoint part) (sub : A ⊆ cells)
    (D : Finset E) (inside : D ⊆ cells.biUnion part) (p q : ℝ) :
    (if activated cells part D = A then SteinerLayerThinning.pieceMass cells part D p q else 0) =
      if D ⊆ A.biUnion part then
        mass cells A p * SteinerConditionalPieces.outcomeMass part A q D else 0 := by
  by_cases eq : activated cells part D = A
  · have covered : D ⊆ A.biUnion part := eq ▸ covered_by_activated cells part inside
    rw [if_pos eq,if_pos covered,SteinerLayerConditionalLaw.mixture cells part disj]
    rw [Finset.sum_eq_single A]
    · simp [covered,SteinerConditionalPieces.outcomeMass]
    · intro B hB different
      by_cases coverB : D ⊆ B.biUnion part
      · have dead := outcome_zero_of_ne disj (Finset.mem_powerset.mp hB) coverB
          (eq.trans_ne different.symm) q
        rw [if_pos coverB]
        change mass cells B p * SteinerConditionalPieces.outcomeMass part B q D = 0
        rw [dead,mul_zero]
      · simp [coverB]
    · intro absent
      exact (absent (Finset.mem_powerset.mpr sub)).elim
  · rw [if_neg eq]
    by_cases covered : D ⊆ A.biUnion part
    · simp [covered,outcome_zero_of_ne disj sub covered eq q]
    · simp [covered]

/-- Joint failure mass inside one dense activation factors into the
activation probability and the conditional mass of the restricted draw. -/
theorem fiber_event (U : Finset E) (cells A : Finset J) (part : J → Finset E)
    (inside : cells.biUnion part ⊆ U) (disj : (cells : Set J).PairwiseDisjoint part)
    (sub : A ⊆ cells) {p q : ℝ} (p0 : 0 < p)
    (active : ∀ j ∈ cells, activeProb (part j) q = p) (P : Finset E → Prop) :
    FiniteBernoulli.eventMass U q
      (fun S => activated cells part (S ∩ cells.biUnion part) = A ∧
        P (S ∩ cells.biUnion part)) =
      mass cells A p * SteinerConditionalPieces.eventMass part A q P := by
  let B := cells.biUnion part
  let B₀ := A.biUnion part
  have Bsub : B₀ ⊆ B := pool_mono sub part
  rw [SteinerLayerThinning.restrict_pushforward U cells part inside disj
    (fun D => activated cells part D = A ∧ P D) p0 active]
  calc
    _ = ∑ D ∈ B.powerset, if D ⊆ B₀ then
          (if P D then mass cells A p * SteinerConditionalPieces.outcomeMass part A q D else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro D hD
      by_cases good : P D
      · simpa only [good,and_true,if_true,B₀] using
          fiber_weight cells A part disj sub D (Finset.mem_powerset.mp hD) p q
      · simp [good]
    _ = ∑ D ∈ B₀.powerset,
          if P D then mass cells A p * SteinerConditionalPieces.outcomeMass part A q D else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext D
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans Bsub,h⟩⟩
    _ = _ := by
      unfold SteinerConditionalPieces.eventMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      by_cases good : P D <;> simp [good]

/-- In particular, the activation has exactly the Bernoulli block law. -/
theorem fiber_mass (U : Finset E) (cells A : Finset J) (part : J → Finset E)
    (inside : cells.biUnion part ⊆ U) (disj : (cells : Set J).PairwiseDisjoint part)
    (sub : A ⊆ cells) {p q : ℝ} (p0 : 0 < p)
    (active : ∀ j ∈ cells, activeProb (part j) q = p) :
    FiniteBernoulli.eventMass U q (fun S => activated cells part (S ∩ cells.biUnion part) = A) =
      mass cells A p := by
  have normal := SteinerConditionalPieces.normalized part A
    (fun i hi j hj ne => disj (sub hi) (sub hj) ne) q
    (fun j hj => active j (sub hj) ▸ p0)
  have factor := fiber_event U cells A part inside disj sub p0 active (fun _ => True)
  unfold SteinerConditionalPieces.eventMass at factor
  simpa only [and_true,if_true,normal,mul_one] using factor


private theorem ambient_mass_partition (U : Finset E) (cells : Finset J)
    (part : J → Finset E) (q : ℝ) (bad : Finset E → Prop) :
    (∑ A ∈ cells.powerset, FiniteBernoulli.eventMass U q
      (fun S => activated cells part (S ∩ cells.biUnion part) = A ∧ bad S)) =
      FiniteBernoulli.eventMass U q bad := by
  unfold FiniteBernoulli.eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  let B := activated cells part (S ∩ cells.biUnion part)
  have bin : B ∈ cells.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single B]
  · simp [B]
  · intro A _ ne
    have different : activated cells part (S ∩ cells.biUnion part) ≠ A := ne.symm
    rw [if_neg (fun h => different h.1)]
  · intro absent
    exact (absent bin).elim

set_option maxHeartbeats 850000 in
/-- Select the dense activation once. For every admissible colouring,
find a sparse exposure with no ambient or colour-specific failure. -/
theorem select {C : Type*} (U : Finset E) (cells : Finset J) (part : J → Finset E)
    (inside : cells.biUnion part ⊆ U) (disj : (cells : Set J).PairwiseDisjoint part)
    {p q θ γ : ℝ} (p0 : 0 < p) (p1 : p < 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (θ0 : 0 < θ)
    (active : ∀ j ∈ cells, activeProb (part j) q = p)
    (denseBad : Finset J → Prop) (ambientBad : Finset E → Prop)
    (legal : Finset J → C → Prop) (transferBad : Finset J → C → Finset E → Prop)
    (room : FiniteBernoulli.eventMass cells p denseBad +
      FiniteBernoulli.eventMass U q ambientBad/θ < 1)
    (slack : θ+γ < 1)
    (perColour : ∀ A ⊆ cells, ¬denseBad A → ∀ colour, legal A colour →
      SteinerConditionalPieces.eventMass part A q (transferBad A colour) ≤ γ) :
    ∃ A ⊆ cells, ¬denseBad A ∧ ∀ colour, legal A colour →
      ∃ S ⊆ U, activated cells part (S ∩ cells.biUnion part) = A ∧
        ¬ambientBad S ∧ ¬transferBad A colour (S ∩ cells.biUnion part) ∧
        S ∩ cells.biUnion part ⊆ A.biUnion part := by
  let act (S : Finset E) := activated cells part (S ∩ cells.biUnion part)
  let fault (A : Finset J) :=
    FiniteBernoulli.eventMass U q (fun S => act S = A ∧ ambientBad S)
  let f (A : Finset J) := fault A/mass cells A p
  have posMass (A : Finset J) : 0 < mass cells A p := by
    unfold mass
    have comp : 0 < 1-p := sub_pos.mpr p1
    positivity
  have nonneg (A : Finset J) : 0 ≤ f A :=
    div_nonneg (FiniteBernoulli.event_nonneg U q0 q1 _) (posMass A).le
  have average : (∑ A ∈ cells.powerset, mass cells A p*f A) =
      FiniteBernoulli.eventMass U q ambientBad := by
    calc
      _ = ∑ A ∈ cells.powerset, fault A := by
        apply Finset.sum_congr rfl
        intro A _
        dsimp only [f]
        field_simp [(posMass A).ne']
      _ = _ := ambient_mass_partition U cells part q ambientBad
  have markov := SteinerConditioning.markov cells f p0.le p1.le θ0 (fun A _ => nonneg A)
  rw [average] at markov
  obtain ⟨A,hA,dense,light⟩ := SteinerConditioning.simultaneous_witness cells p0.le p1.le
    denseBad (fun A => θ ≤ f A) ((add_le_add le_rfl markov).trans_lt room)
  refine ⟨A,hA,dense,?_⟩
  intro colour colourOK
  have ambientLight : fault A < θ*mass cells A p :=
    (div_lt_iff₀ (posMass A)).mp (lt_of_not_ge light)
  have transferLight :
      FiniteBernoulli.eventMass U q (fun S => act S = A ∧
        transferBad A colour (S ∩ cells.biUnion part)) ≤ mass cells A p*γ := by
    rw [fiber_event U cells A part inside disj hA p0 active (transferBad A colour)]
    exact mul_le_mul_of_nonneg_left (perColour A hA dense colour colourOK) (posMass A).le
  by_contra absent
  have fail (S : Finset E) (hS : S ⊆ U) (fiber : act S = A) :
      (act S = A ∧ ambientBad S) ∨ (act S = A ∧ transferBad A colour (S ∩ cells.biUnion part)) := by
    by_cases badAmbient : ambientBad S
    · exact Or.inl ⟨fiber,badAmbient⟩
    · right
      refine ⟨fiber,?_⟩
      by_contra badColour
      have supported : S ∩ cells.biUnion part ⊆ A.biUnion part :=
        fiber ▸ covered_by_activated cells part Finset.inter_subset_right
      exact absent ⟨S,hS,fiber,badAmbient,badColour,supported⟩
  have bound : mass cells A p ≤ fault A + mass cells A p*γ := by
    calc
      _ = FiniteBernoulli.eventMass U q (fun S => act S = A) :=
        (fiber_mass U cells A part inside disj hA p0 active).symm
      _ ≤ FiniteBernoulli.eventMass U q (fun S =>
        (act S = A ∧ ambientBad S) ∨
          (act S = A ∧ transferBad A colour (S ∩ cells.biUnion part))) :=
        FiniteBernoulli.event_mono U q0 q1 fail
      _ ≤ _ := (FiniteBernoulli.event_or_le U q0 q1 _ _).trans (add_le_add le_rfl transferLight)
  have impossible := mul_lt_mul_of_pos_left slack (posMass A)
  linarith only [ambientLight,bound,impossible,mul_add (mass cells A p) θ γ]


open SteinerLayerCoupling SteinerMultipleExposure SteinerUnionRate SteinerLayerUniformRates in
/-- Specialization to the activated bicliques of the matching layers.
The ambient event uses the full projected exposure at the union rate. -/
theorem select_layers {I J V : Type*} [Fintype V]
    (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    {C : ℕ} (size : ∀ i ∈ L, ∀ j ∈ labels i, (W i j).card = C)
    {q θ tail ε γ μ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (θ0 : 0 < θ)
    (p0 : 0 < rate (Fintype.card V)) (p1 : rate (Fintype.card V) < 1)
    (law : rate (Fintype.card V) = unionRate (C^2) q)
    (denseBad : Finset (I × Finset J) → Prop) (ambientBad : Finset (Sym2 V) → Prop)
    (legal : Finset (I × Finset J) → SimpleGraph V → Prop)
    (room : FiniteBernoulli.eventMass (cells L labels) (rate (Fintype.card V)) denseBad +
      FiniteBernoulli.eventMass (⊤ : SimpleGraph V).edgeFinset (unionRate L.card q) ambientBad/θ < 1)
    (slack : θ+tail < 1)
    (perColour : ∀ A ⊆ cells L labels, ¬denseBad A → ∀ R, legal A R →
      SteinerLayerRegularityTransfer.failureMass W L A R q ε γ μ ≤ tail) :
    ∃ A ⊆ cells L labels, ¬denseBad A ∧ ∀ R, legal A R →
      ∃ S ⊆ L ×ˢ (⊤ : SimpleGraph V).edgeFinset,
        activated (cells L labels) (taggedPool W) (S ∩ eligible L labels W) = A ∧
        ¬ambientBad (seen S) ∧
        ¬SteinerLayerRegularityTransfer.BadPair W A R ε γ μ
          (unionRate L.card (rate (Fintype.card V))) (unionRate L.card q)
          (S ∩ eligible L labels W) ∧
        S ∩ eligible L labels W ⊆ A.biUnion (taggedPool W) := by
  let U := (⊤ : SimpleGraph V).edgeFinset
  have within : eligible L labels W ⊆ L ×ˢ U := by
    intro e he
    obtain ⟨hl,edge⟩ := (mem_eligible L labels W e).mp he
    exact Finset.mem_product.mpr ⟨hl, SimpleGraph.edgeFinset_mono le_top edge⟩
  have pools (z : I × Finset J) (hz : z ∈ cells L labels) :
      activeProb (taggedPool W z) q = rate (Fintype.card V) := by
    obtain ⟨hl,pair⟩ := (mem_cells L labels z).mp hz
    rw [activeProb,taggedPool,card_tagged,
      SteinerBipartiteCells.pool_card (W z.1) (labels z.1)
        (matching _ hl) (size _ hl) pair,law]
    rfl
  have jointRoom : FiniteBernoulli.eventMass (cells L labels) (rate (Fintype.card V)) denseBad +
      FiniteBernoulli.eventMass (L ×ˢ U) q (fun S => ambientBad (seen S))/θ < 1 := by
    rw [SteinerReserveCoupling.seen_event]
    exact room
  have indexEq : (Classical.decEq (I × Finset J)) =
      (inferInstance : DecidableEq (I × Finset J)) := Subsingleton.elim _ _
  have tagEq : (Classical.decEq (I × Sym2 V)) =
      (inferInstance : DecidableEq (I × Sym2 V)) := Subsingleton.elim _ _
  have poolEq (A : Finset (I × Finset J)) :
      @Finset.biUnion _ _ (Classical.decEq _) A (taggedPool W) = A.biUnion (taggedPool W) :=
    congrArg (fun dec => @Finset.biUnion _ _ dec A (taggedPool W)) tagEq
  have withinClassical :
      @Finset.biUnion _ _ (Classical.decEq _) (cells L labels) (taggedPool W) ⊆ L ×ˢ U :=
    (poolEq _).symm ▸ within
  have denseEq : @FiniteBernoulli.eventMass _ (Classical.decEq _) (cells L labels)
      (rate (Fintype.card V)) denseBad =
      FiniteBernoulli.eventMass (cells L labels) (rate (Fintype.card V)) denseBad :=
    congrArg (fun dec => @FiniteBernoulli.eventMass _ dec (cells L labels)
      (rate (Fintype.card V)) denseBad) indexEq
  have ambientEq : @FiniteBernoulli.eventMass _ (Classical.decEq _) (L ×ˢ U) q
      (fun S => ambientBad (seen S)) =
      FiniteBernoulli.eventMass (L ×ˢ U) q (fun S => ambientBad (seen S)) :=
    congrArg (fun dec => @FiniteBernoulli.eventMass _ dec (L ×ˢ U) q
      (fun S => ambientBad (seen S))) tagEq
  let BadPair (A : Finset (I × Finset J)) (R : SimpleGraph V) :=
    SteinerLayerRegularityTransfer.BadPair W A R ε γ μ
      (unionRate L.card (rate (Fintype.card V))) (unionRate L.card q)
  have transferClassical (A : Finset (I × Finset J)) (hA : A ⊆ cells L labels)
      (hGood : ¬denseBad A) (R : SimpleGraph V) (hR : legal A R) :
      @SteinerConditionalPieces.eventMass _ _ (Classical.decEq _) (taggedPool W) A q
        (BadPair A R) ≤ tail := by
    have eq := congrArg (fun dec => @SteinerConditionalPieces.eventMass _ _ dec
      (taggedPool W) A q (BadPair A R)) tagEq
    rw [eq]
    exact perColour A hA hGood R hR
  obtain ⟨A,hA,hDense,forColour⟩ := select (L ×ˢ U) (cells L labels) (taggedPool W)
    withinClassical (pool_partition L labels W matching) p0 p1 q0 q1 θ0 pools denseBad
    (fun S => ambientBad (seen S)) legal BadPair
    (by rw [denseEq,ambientEq]; exact jointRoom) slack transferClassical
  refine ⟨A,hA,hDense,?_⟩
  intro R hR
  obtain ⟨S,hS,hAct,hAmbient,hTransfer,hSupport⟩ := forColour R hR
  have interEq : (letI := Classical.decEq (I × Sym2 V)
    S ∩ (cells L labels).biUnion (taggedPool W)) = S ∩ eligible L labels W :=
    congrArg (fun dec : DecidableEq (I × Sym2 V) => letI := dec
      S ∩ (cells L labels).biUnion (taggedPool W)) tagEq
  have activation : activated (cells L labels) (taggedPool W) (S ∩ eligible L labels W) = A :=
    interEq ▸ hAct
  have transfer : ¬BadPair A R (S ∩ eligible L labels W) := interEq ▸ hTransfer
  have support : S ∩ eligible L labels W ⊆ A.biUnion (taggedPool W) :=
    poolEq A ▸ interEq ▸ hSupport
  exact ⟨S,hS,activation,hAmbient,transfer,support⟩


open Filter SteinerLayerCoupling SteinerLayerMultiplicity SteinerLayerUniformRates SteinerUnionRate
  SteinerProjectedCutTail in
/-- The conditional tail is eventually uniform in the activation and the
colouring because the threshold can use the deterministic maximum loss. -/
theorem eventually_uniform_transfer_window {S : Type*} {l : Filter S}
    (I J V : S → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a))
    (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i ∈ L a, ((labels a i : Finset (J a)) : Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i ∈ L a, ∀ j ∈ labels a i, (B a i j).card = C)
    (q : S → ℝ) (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {k K δlo δhi ε γ μ η : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδlo : 0 ≤ δlo) (hδhi : δhi < 1/10)
    (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1) (gap : ε < γ) (hη : η ≤ 1) (scale : η ≤ μ)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (activation : ∀ a, rate (Fintype.card (V a)) = unionRate (C^2) (q a))
    (lower : ∀ᶠ a in l, k*(Fintype.card (V a):ℝ)^(1/2+δlo:ℝ) ≤ (L a).card)
    (upper : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δhi:ℝ)) :
    ∀ᶠ a in l, ∀ A ⊆ cells (L a) (labels a),
      ((repeatedEdges (B a) (L a) A).card:ℝ) ≤ (Fintype.card (V a):ℝ)^(3/2:ℝ) →
      (∀ e : Sym2 (V a), (hits (B a) (L a) A e).card ≤ 5) →
      SteinerLayerRegularityTransfer.UpperUniform (B a) (L a) A (rate (Fintype.card (V a))) η →
      ∀ R : SimpleGraph (V a),
        SteinerLayerRegularityTransfer.failureMass (B a) (L a) A R (q a) ε γ μ ≤
          2*Real.exp (-(Fintype.card (V a):ℝ)) := by
  let n (a : S) := Fintype.card (V a)
  let z (a : S) := (L a).card
  let M (a : S) := 4*(n a:ℝ)^(3/2:ℝ)
  let κ := (γ-ε)*ε^2*μ^2
  let ν := ε/2
  have κ0 : 0 < κ := mul_pos (mul_pos (sub_pos.mpr gap) (pow_pos hε 2)) (pow_pos hμ 2)
  have ν0 : 0 < ν := by dsimp [ν]; positivity
  have thresholds := SteinerConditionalThreshold.along_window n z q M grow hC hk hK hδlo hδhi
    κ0 ν0 hq hq1 activation lower upper (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [thresholds,grow.eventually_ge_atTop 2,lower] with a budget order low
  intro A hA dup cap host R
  let p := rate (n a)
  let P := unionRate (z a) p
  let Q := unionRate (z a) (q a)
  let H := κ*P*(n a:ℝ)^2
  have Ntwo : (1:ℝ) < n a := by
    exact_mod_cast (show 1 < Fintype.card (V a) by omega)
  have N0 : (0:ℝ) < n a := zero_lt_one.trans Ntwo
  have layers : 0 < z a := by
    exact_mod_cast (mul_pos hk (Real.rpow_pos_of_pos N0 _)).trans_le low
  have p0 : 0 < p := div_pos (Real.log_pos Ntwo) N0
  have P0 : 0 < P := p0.trans_le (SteinerConditionalRate.single_le_union _ layers
    (rate_mem (n a)).1 (rate_mem (n a)).2)
  have Q0 : 0 ≤ Q := (hq a).trans (SteinerConditionalRate.single_le_union _ layers (hq a) (hq1 a))
  have qp : q a ≤ p := (SteinerConditionalRate.single_le_union _ (pow_pos hC 2)
    (hq a) (hq1 a)).trans_eq (activation a).symm
  have lossBound : (loss (B a) (L a) A 5 : ℝ) ≤ M a := by
    dsimp [M,loss]
    push_cast
    norm_num
    linarith only [dup]
  have H0 : 0 < H := budget.1
  have transferBudget : SteinerConditionalThreshold.eta ν*(q a/p)+|q a/p-Q/P|+
      2*(loss (B a) (L a) A 5 : ℝ)/H ≤ ν*(Q/P) := by
    have lossDiv : 2*(loss (B a) (L a) A 5 : ℝ)/H ≤ 2*M a/H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lossBound (by norm_num)) H0.le
    exact (add_le_add le_rfl lossDiv).trans budget.2.1
  apply (SteinerLayerRegularityTransfer.compare (B a) (L a) A R (q a)
    hμ hε hε1 gap hη scale (by omega) P0 Q0 (hq a) (hq1 a) host).trans
  exact SteinerConditionalUniform.finite_claim7 (B a) (L a) (labels a) (matching a) C hC (size a)
    A hA R 5 cap p0 (hq a) (hq1 a) qp (activation a)
    (SteinerConditionalThreshold.eta_bounds ν0).1 (SteinerConditionalThreshold.eta_bounds ν0).2.1
    H0 transferBudget budget.2.2

open Filter SteinerLayerCoupling SteinerLayerMultiplicity SteinerLayerUniformRates SteinerUnionRate
  SteinerProjectedCutTail in
/-- The common-exponent specialization of the window bound. -/
theorem eventually_uniform_transfer {S : Type*} {l : Filter S}
    (I J V : S → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a))
    (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i ∈ L a, ((labels a i : Finset (J a)) : Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i ∈ L a, ∀ j ∈ labels a i, (B a i j).card = C)
    (q : S → ℝ) (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {k K δ ε γ μ η : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ < 1/10)
    (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1) (gap : ε < γ) (hη : η ≤ 1) (scale : η ≤ μ)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (activation : ∀ a, rate (Fintype.card (V a)) = unionRate (C^2) (q a))
    (lower : ∀ᶠ a in l, k*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ) ≤ (L a).card)
    (upper : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    ∀ᶠ a in l, ∀ A ⊆ cells (L a) (labels a),
      ((repeatedEdges (B a) (L a) A).card:ℝ) ≤ (Fintype.card (V a):ℝ)^(3/2:ℝ) →
      (∀ e : Sym2 (V a), (hits (B a) (L a) A e).card ≤ 5) →
      SteinerLayerRegularityTransfer.UpperUniform (B a) (L a) A (rate (Fintype.card (V a))) η →
      ∀ R : SimpleGraph (V a),
        SteinerLayerRegularityTransfer.failureMass (B a) (L a) A R (q a) ε γ μ ≤
          2*Real.exp (-(Fintype.card (V a):ℝ)) :=
  eventually_uniform_transfer_window I J V B L labels matching hC size q grow hk hK hδ hδ1 hμ hε hε1 gap hη scale hq hq1 activation lower upper

end SteinerColourDependentSelection
