import notes.Erdos559.SteinerRandomHostBudget
import notes.Erdos559.SteinerMatchingLayerMono
import notes.Erdos559.SteinerLayerCuts
import notes.Erdos559.SteinerTaggedLayerSelection
import notes.Erdos559.SteinerAffineOrderScaling

/-!
# A fixed host for the tagged matching layers

The activation set is indexed by a layer and an unordered pair of its
original block labels. The same set builds both the powered host used
for the monochromatic core and the biclique subgraph used for cuts.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open scoped Classical BigOperators Topology

namespace SteinerFixedHostBudget

universe u v w

/-- Fixed first-stage data. Each active layer is a matching of
selected blocks, so its fibres embed in the common vertex type. -/
structure Packing (I : Type u) (J : Type v) (V : Type w) (C : ℕ) where
  blocks : J → Finset V
  selected : Finset J
  layers : Finset I
  labels : I → Finset J
  selected_labels : ∀ i ∈ layers, labels i ⊆ selected
  matching : ∀ i ∈ layers, (labels i : Set J).PairwiseDisjoint blocks
  uniform : ∀ i ∈ layers, ∀ j ∈ labels i, (blocks j).card = C

namespace Packing

variable {I : Type u} {J : Type v} {V : Type w} {C : ℕ}

abbrev Vertices (D : Packing I J V C) (i : ↥D.layers) := ↥(D.labels i.val)

abbrev Tag (I J : Type*) := I × Finset J

def base (D : Packing I J V C) : SimpleGraph V :=
  SteinerCut.blockGraph D.blocks D.selected

noncomputable def activations (D : Packing I J V C) : Finset (Tag I J) :=
  SteinerLayerCoupling.cells D.layers D.labels

private theorem matching_fibres (D : Packing I J V C) (i : ↥D.layers) :
    Pairwise fun a b : D.Vertices i => Disjoint (D.blocks a.val) (D.blocks b.val) :=
  fun a b ne => D.matching i.val i.property a.property b.property
    (fun e => ne (Subtype.ext e))

noncomputable def embed (D : Packing I J V C) (i : ↥D.layers) :
    D.Vertices i × Fin C ↪ V :=
  SteinerMatchingLayerMono.vertexMap (fun a : D.Vertices i => D.blocks a.val)
    (D.matching_fibres i) (fun a => D.uniform i.val i.property a.val a.property)

theorem embed_mem (D : Packing I J V C) (i : ↥D.layers) (a : D.Vertices i) (k : Fin C) :
    D.embed i (a,k) ∈ D.blocks a.val :=
  SteinerMatchingLayerMono.vertex_mem _ (D.matching_fibres i)
    (fun a => D.uniform i.val i.property a.val a.property) (a,k)

theorem exists_slot (D : Packing I J V C) (i : ↥D.layers) (a : D.Vertices i)
    {x : V} (hx : x ∈ D.blocks a.val) : ∃ k : Fin C, D.embed i (a,k) = x := by
  let f (k : Fin C) : ↥(D.blocks a.val) := ⟨D.embed i (a,k),D.embed_mem i a k⟩
  have inj : Function.Injective f := by
    intro x y h
    have same : D.embed i (a,x) = D.embed i (a,y) := congrArg Subtype.val h
    exact congrArg Prod.snd ((D.embed i).injective same)
  have same : Fintype.card (Fin C) = Fintype.card ↥(D.blocks a.val) := by
    rw [Fintype.card_fin,Fintype.card_coe,D.uniform i.val i.property a.val a.property]
  have surj : Function.Surjective f := by
    by_contra absent
    have small := Fintype.card_lt_of_injective_not_surjective f inj absent
    omega
  obtain ⟨k,h⟩ := surj ⟨x,hx⟩
  exact ⟨k,congrArg Subtype.val h⟩

/-- The diagonal singleton tags are harmless. The raw layer graph
only uses distinct pairs, and the complete activation space only
contains two-element sets. -/
noncomputable def label (D : Packing I J V C) (i : ↥D.layers) :
    Sym2 (D.Vertices i) ↪ Tag I J := by
  let f : D.Vertices i ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨fun e => (i.val,(f.sym2Map e).toFinset),?_⟩
  intro x y h
  apply f.sym2Map.injective
  apply Sym2.ext
  intro a
  simpa only [Sym2.mem_toFinset] using
    (Iff.of_eq (congrArg (fun T => a ∈ T) (congrArg Prod.snd h)))

theorem label_mk (D : Packing I J V C) (i : ↥D.layers) (a b : D.Vertices i) :
    D.label i s(a,b) = (i.val,{a.val,b.val}) := by
  simp [label,Function.Embedding.sym2Map,Sym2.toFinset_mk_eq]

noncomputable def raw (D : Packing I J V C) (A : Finset (Tag I J)) (i : ↥D.layers) :
    SimpleGraph (D.Vertices i) :=
  SparseLayerDegree.layer (D.label i) A

/-- The host is fixed by the activation alone. A later choice of
conditionally thinned edges does not enter this definition. -/
noncomputable def host (D : Packing I J V C) (A : Finset (Tag I J)) : SimpleGraph V :=
  SteinerHostBudget.host C D.base Finset.univ (D.raw A) D.embed

theorem base_le (D : Packing I J V C) (A : Finset (Tag I J)) : D.base ≤ D.host A :=
  le_sup_left

theorem layer_le (D : Packing I J V C) (A : Finset (Tag I J)) (i : ↥D.layers) :
    SteinerHostBudget.layerGraph C (D.raw A i) (D.embed i) ≤ D.host A := by
  exact (Finset.le_sup (f := fun j => SteinerHostBudget.layerGraph C (D.raw A j) (D.embed j))
    (Finset.mem_univ i)).trans le_sup_right

theorem within (D : Packing I J V C) (A : Finset (Tag I J)) (i : ↥D.layers)
    (a : D.Vertices i) : (D.host A).IsClique (D.blocks a.val : Set V) := by
  intro x hx y hy ne
  exact D.base_le A ⟨ne,a.val,D.selected_labels i.val i.property a.property,hx,hy⟩

theorem between (D : Packing I J V C) (A : Finset (Tag I J)) (i : ↥D.layers)
    {a b : D.Vertices i} (path : (CubeBlowup.cube (D.raw A i)).Adj a b)
    {x y : V} (hx : x ∈ D.blocks a.val) (hy : y ∈ D.blocks b.val) :
    (D.host A).Adj x y := by
  obtain ⟨p,rfl⟩ := D.exists_slot i a hx
  obtain ⟨q,rfl⟩ := D.exists_slot i b hy
  exact D.layer_le A i (SimpleGraph.map_adj_apply.mpr path)

theorem activated_between (D : Packing I J V C) (A : Finset (Tag I J)) (i : ↥D.layers)
    {a b : D.Vertices i} (ne : a ≠ b) (active : (i.val,{a.val,b.val}) ∈ A)
    {x y : V} (hx : x ∈ D.blocks a.val) (hy : y ∈ D.blocks b.val) :
    (D.host A).Adj x y := by
  have edge : (D.raw A i).Adj a b := ⟨ne,by rwa [D.label_mk]⟩
  apply D.between A i _ hx hy
  exact ⟨ne,SimpleGraph.Walk.cons edge SimpleGraph.Walk.nil,by simp⟩

theorem activated_le (D : Packing I J V C) {A : Finset (Tag I J)}
    (supported : A ⊆ D.activations) :
    SteinerLayerCuts.graph (fun _ : I => D.blocks) A ≤ D.host A := by
  intro x y edge
  have inside : s(x,y) ∈ SteinerLayerCuts.selectedEdges (fun _ : I => D.blocks) A := edge.1
  obtain ⟨⟨i,P⟩,active,pool⟩ := Finset.mem_biUnion.mp inside
  obtain ⟨iL,eligible⟩ := (SteinerLayerCoupling.mem_cells D.layers D.labels (i,P)).mp (supported active)
  obtain ⟨a,ha,b,hb,ab,rfl,x',hx,y',hy,_,eq⟩ :=
    SteinerBipartiteCells.witnesses D.blocks (D.labels i) eligible pool
  let j : ↥D.layers := ⟨i,iL⟩
  let a' : D.Vertices j := ⟨a,ha⟩
  let b' : D.Vertices j := ⟨b,hb⟩
  have step : (D.host A).Adj x' y' := D.activated_between A j
    (a := a') (b := b') (fun e => ab (congrArg Subtype.val e)) active hx hy
  change s(x,y) ∈ (D.host A).edgeSet
  rw [←eq]
  exact step



/-- A supported tagged thinning projects to an actual subgraph of
the fixed host. -/
theorem thin_le (D : Packing I J V C) {A : Finset (Tag I J)} (supported : A ⊆ D.activations)
    (T : Finset (I × Sym2 V))
    (thin : T ⊆ A.biUnion (SteinerLayerCoupling.taggedPool (fun _ : I => D.blocks))) :
    fromEdgeSet (SteinerMultipleExposure.seen T : Set (Sym2 V)) ≤ D.host A := by
  apply le_trans _ (D.activated_le supported)
  apply SimpleGraph.fromEdgeSet_mono
  intro e he
  obtain ⟨⟨j,f⟩,hf,eq⟩ := Finset.mem_image.mp he
  change f = e at eq
  subst e
  obtain ⟨tag,hTag,hEdge⟩ := Finset.mem_biUnion.mp (thin hf)
  exact Finset.mem_biUnion.mpr ⟨tag,hTag,
    (SteinerLayerCoupling.mem_tagged _ _ (j,f)).mp hEdge |>.2⟩

def Valid [Fintype V] (D : Packing I J V C) (δ : ℝ) : Prop :=
  let n := Fintype.card V
  (D.base.edgeSet.ncard : ℝ) ≤ (n:ℝ)^2*SteinerMatchingRates.probability δ n ∧
    (D.layers.card : ℝ) ≤ 2*(n:ℝ)*SteinerMatchingRates.probability δ n/C

def EdgeBound [Fintype V] (D : Packing I J V C) (δ : ℝ) (A : Finset (Tag I J)) : Prop :=
  ((D.host A).edgeSet.ncard : ℝ) ≤ (Fintype.card V:ℝ)^(3/2+2*δ : ℝ)

theorem layer_order_le [Fintype V] (D : Packing I J V C) (C0 : 0 < C) (i : ↥D.layers) :
    Fintype.card (D.Vertices i) ≤ Fintype.card V/C := by
  apply (Nat.le_div_iff_mul_le C0).mpr
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_embedding (D.embed i)

theorem layer_card_le [Fintype V] (D : Packing I J V C) (C2 : 2 ≤ C)
    {δ : ℝ} (δHalf : δ < 1/2) (valid : D.Valid δ) :
    D.layers.card ≤ Fintype.card V := by
  let n := Fintype.card V
  have two : (2:ℝ) ≤ C := by exact_mod_cast C2
  have C0 : (0:ℝ) < C := by linarith only [two]
  have step := (SteinerMatchingRates.probability_mem δHalf n).2
  have base : (D.layers.card:ℝ) ≤ 2*(n:ℝ)*SteinerMatchingRates.probability δ n/C := valid.2
  apply (Nat.cast_le (α := ℝ)).mp
  apply base.trans
  apply (div_le_iff₀ C0).mpr
  calc
    _ ≤ (2*(n:ℝ))*1 := mul_le_mul_of_nonneg_left step (by positivity)
    _ = (n:ℝ)*2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left two (Nat.cast_nonneg _)

theorem number_tests [Fintype V] (D : Packing I J V C) (C2 : 2 ≤ C)
    {δ : ℝ} (δHalf : δ < 1/2) (valid : D.Valid δ) :
    ∑ i : ↥D.layers, Fintype.card (D.Vertices i) ≤ (Fintype.card V)^2 := by
  let n := Fintype.card V
  have C0 : 0 < C := by omega
  calc
    _ ≤ ∑ _i : ↥D.layers, n := Finset.sum_le_sum (fun i _ =>
      (D.layer_order_le C0 i).trans (Nat.div_le_self _ _))
    _ = D.layers.card*n := by simp
    _ ≤ n*n := Nat.mul_le_mul_right _ (D.layer_card_le C2 δHalf valid)
    _ = _ := (pow_two _).symm


end Packing

/-- The probability budget on the actual activation tags used by
SteinerColourDependentSelection.select_layers. -/
theorem eventually_failure_bound (C : ℕ) (C15 : 15 ≤ C) {δ : ℝ}
    (δ0 : 0 < δ) (δHalf : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type u} {J : Type v} {V : Type w} [Fintype V]
      (D : Packing I J V C), Fintype.card V = n → D.Valid δ →
      eventMass D.activations (SteinerLayerUniformRates.rate n) (fun A => ¬ D.EdgeBound δ A)
        ≤ 1/(n:ℝ) := by
  have C0 : 0 < C := by omega
  have C2 : 2 ≤ C := by omega
  filter_upwards [SteinerHostBudget.lemma515.{u,w,v} C C0 δ δ0,eventually_ge_atTop (2:ℕ)]
    with n edgeSum n2
  intro I J V _ D order valid
  subst n
  apply le_trans _ (SparseLayerDegree.maxDegree_tail D.Vertices D.activations Finset.univ D.label
    n2 C15 (fun i _ => D.layer_order_le C0 i) (D.number_tests C2 δHalf valid))
  apply event_mono _ (SparseLayerDegree.rate_nonneg _ n2) (SparseLayerDegree.rate_le_one _ n2)
  intro A _ tooLarge
  by_contra! noHigh
  have layers : ((Finset.univ : Finset ↥D.layers).card : ℝ) ≤
      2*(Fintype.card V:ℝ)*(Fintype.card V:ℝ)^(δ-1/2)/C := by
    simpa only [Finset.card_univ,Fintype.card_coe,SteinerMatchingRates.probability] using valid.2
  exact tooLarge (edgeSum ↥D.layers V D.Vertices D.base Finset.univ (D.raw A) D.embed rfl
    valid.1 layers (fun i hi => (noHigh i hi).le))

/-- The edge budget can be included as one of the dense activation
conditions when selecting a fixed host before colouring it. -/
theorem failure_union_bound {I : Type u} {J : Type v} {V : Type w} [Fintype V]
    {C : ℕ} (D : Packing I J V C) (n2 : 2 ≤ Fintype.card V) {δ e b : ℝ}
    (denseBad : Finset (Packing.Tag I J) → Prop)
    (denseTail : eventMass D.activations (SteinerLayerUniformRates.rate (Fintype.card V))
      denseBad ≤ b)
    (edgeTail : eventMass D.activations (SteinerLayerUniformRates.rate (Fintype.card V))
      (fun A => ¬ D.EdgeBound δ A) ≤ e) :
    eventMass D.activations (SteinerLayerUniformRates.rate (Fintype.card V))
      (fun A => denseBad A ∨ ¬ D.EdgeBound δ A) ≤ b+e := by
  have p0 := SparseLayerDegree.rate_nonneg _ n2
  have p1 := SparseLayerDegree.rate_le_one _ n2
  exact (event_or_le D.activations p0 p1 _ _).trans (add_le_add denseTail edgeTail)


/-- The selected number of matching layers meets the budget used for
the edge count. -/
theorem eventually_tag_bound (C : ℕ) (C2 : 2 ≤ C) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (SteinerTaggedRateWindow.tagCount (C^2) (SteinerMatchingRates.probability δ n)
        (SteinerLayerUniformRates.rate n):ℝ)
        ≤ 2*(n:ℝ)*SteinerMatchingRates.probability δ n/C := by
  let r (n : ℕ) := SteinerDegreeConcentration.replication n C
  have C0 : (0:ℝ) < C := by exact_mod_cast (show 0<C by omega)
  filter_upwards [SteinerTaggedLayerSelection.eventually_count_fits C2
    (by linarith only [δ0] : 0 < δ+1/2) (show (0:ℝ)<1 by norm_num)] with n count
  rw [sub_zero,one_mul] at count
  let p := SteinerMatchingRates.probability δ n
  have p0 : 0 ≤ p := by dsimp [p,SteinerMatchingRates.probability]; positivity
  have rcap : C*r n ≤ 2*n := by
    have d : r n*(C-1) ≤ n-1 := Nat.div_mul_le_self (n-1) (C-1)
    have hC : C ≤ 2*(C-1) := by omega
    calc
      _ ≤ (2*(C-1))*r n := Nat.mul_le_mul_right _ hC
      _ = 2*(r n*(C-1)) := by ring
      _ ≤ 2*(n-1) := Nat.mul_le_mul_left 2 d
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
  have rbound : (C:ℝ)*(r n:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast rcap
  apply count.trans
  apply (le_div_iff₀ C0).mpr
  have h := mul_le_mul_of_nonneg_left rbound p0
  change (p*(r n:ℝ))*(C:ℝ) ≤ 2*(n:ℝ)*p
  nlinarith only [h]

/-- At the matching-stage probability the selected Steiner blocks exceed
the base graph budget with mass at most one over the host order. -/
theorem eventually_base_tail (C : ℕ) (C2 : 2 ≤ C) {δ : ℝ} (δ0 : 0 < δ)
    (δHalf : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : Type v} {V : Type w} [Fintype V]
      (B : J → Finset V) (blocks : Finset J), Fintype.card V = n →
      SteinerCut.PairDesign B blocks → (∀ j ∈ blocks, (B j).card ≤ C) →
      eventMass blocks (SteinerMatchingRates.probability δ n)
        (fun A => (n:ℝ)^2*SteinerMatchingRates.probability δ n <
          ((SteinerCut.blockGraph B A).edgeSet.ncard:ℝ)) ≤ 1/(n:ℝ) := by
  have C0 : (0:ℝ) < C.choose 2 := by exact_mod_cast Nat.choose_pos C2
  have H0 : 0 < (3/2:ℝ)+δ := by linarith only [δ0]
  have atTopN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have coeff : 0 < 1/(24*(C.choose 2:ℝ)) := by positivity
  have little := atTopN.eventually ((isLittleO_log_rpow_atTop H0).bound coeff)
  filter_upwards [little,eventually_ge_atTop (2:ℕ)] with n cheap n2
  intro J V _ B blocks order design sizes
  subst n
  let n := Fintype.card V
  let p := SteinerMatchingRates.probability δ n
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have range := SteinerMatchingRates.probability_mem δHalf n
  have p0 : 0 ≤ p := range.1
  have p1 : p ≤ 1 := range.2
  have powSize : (n:ℝ)^((3/2:ℝ)+δ) = p*(n:ℝ)^2 := by
    dsimp [p,SteinerMatchingRates.probability]
    rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add n0]
    congr 1
    ring
  change ‖Real.log (n:ℝ)‖ ≤ 1/(24*(C.choose 2:ℝ))*‖(n:ℝ)^((3/2:ℝ)+δ)‖ at cheap
  rw [Real.norm_of_nonneg (Real.log_nonneg n1),Real.norm_of_nonneg
    (Real.rpow_nonneg n0.le _),powSize] at cheap
  have budget : 24*(C.choose 2:ℝ)*Real.log n/1^2 ≤ p*(n:ℝ)^2 := by
    have h := (le_div_iff₀ (show 0 < 24*(C.choose 2:ℝ) by positivity)).mp
      (show Real.log n ≤ (p*(n:ℝ)^2)/(24*(C.choose 2:ℝ)) by rwa [one_div,mul_comm,←div_eq_mul_inv] at cheap)
    nlinarith only [h]
  apply le_trans _ (SteinerLemma54.badMass_le_inv B blocks design n2 C2 sizes p0 p1
    zero_lt_one le_rfl budget)
  apply event_mono blocks p0 p1
  intro A _ tooLarge
  exact (SteinerLemma54.upper_budget n p0 (show (1:ℝ) ≤ 1 by rfl)).trans_lt tooLarge

/-- A fixed first-stage sample supplies both the base edge budget and the
prescribed number of covering, pairwise edge-disjoint matching layers. -/
theorem eventually_exists_packing (C : ℕ) (C2 : 2 ≤ C) {δ η : ℝ}
    (δ0 : 0 < δ) (δHalf : δ < 1/2) (η0 : 0 < η) (η1 : η < 1)
    {J : ℕ → Type v} (n : ℕ → ℕ) (B : ∀ j, J j → Finset (Fin (n j)))
    (blocks : ∀ j, Finset (J j)) (design : ∀ j, SteinerCut.PairDesign (B j) (blocks j))
    (uniform : ∀ j b, b ∈ blocks j → ((B j) b).card = C) (grow : Tendsto n atTop atTop) :
    ∀ᶠ j in atTop, ∃ k : ℕ, ∃ D : Packing (Fin k) (J j) (Fin (n j)) C,
      D.blocks = B j ∧ D.selected ⊆ blocks j ∧ D.Valid δ ∧
        D.layers.card = SteinerTaggedRateWindow.tagCount (C^2)
          (SteinerMatchingRates.probability δ (n j)) (SteinerLayerUniformRates.rate (n j)) ∧
        (D.layers : Set (Fin k)).PairwiseDisjoint D.labels ∧
        ∀ i ∈ D.layers, (1-η)*(n j:ℝ) ≤ ((D.labels i).biUnion D.blocks).card := by
  have whp := SteinerMatchingVerified.lemma513 C C2 δ0 δHalf η0 n B blocks design uniform grow
  have matchLarge := whp.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have baseLarge := grow.eventually (eventually_base_tail.{v,0} C C2 δ0 δHalf)
  have tagCount := grow.eventually (eventually_tag_bound C C2 δ0)
  have fits := grow.eventually (SteinerTaggedLayerSelection.eventually_count_fits C2
    (by linarith only [δ0] : 0 < δ+1/2) η1)
  filter_upwards [matchLarge,baseLarge,tagCount,fits,grow.eventually_ge_atTop 3]
    with j matchingTail baseTail tagBound req n3
  let p := SteinerMatchingRates.probability δ (n j)
  let t := SteinerMatchingRates.expectedDegree C δ (n j)
  let y := SteinerLayerUniformRates.rate (n j)
  let z := SteinerTaggedRateWindow.tagCount (C^2) p y
  let baseBad (A : Finset (J j)) :=
    (n j:ℝ)^2*p < ((SteinerCut.blockGraph (B j) A).edgeSet.ncard:ℝ)
  let matchBad (A : Finset (J j)) :=
    ¬SteinerAlmostPerfect.HasClasses (B j) A t η
  have baseMass : eventMass (blocks j) p baseBad ≤ 1/(n j:ℝ) :=
    baseTail (B j) (blocks j) (Fintype.card_fin _) (design j) (fun b hb => (uniform j b hb).le)
  have matchMass : eventMass (blocks j) p matchBad < (1/2:ℝ) := matchingTail
  have nR : (3:ℝ) ≤ n j := by exact_mod_cast n3
  have frac : (1:ℝ)/(n j:ℝ) ≤ 1/3 := by
    apply (div_le_iff₀ (show (0:ℝ)<n j by linarith only [nR])).mpr
    linarith only [nR]
  have room : eventMass (blocks j) p baseBad + eventMass (blocks j) p matchBad < 1 := by
    linarith only [baseMass,matchMass,frac]
  have range := SteinerMatchingRates.probability_mem δHalf (n j)
  obtain ⟨A,hA,hBase,hMatch⟩ :=
    SteinerConditioning.simultaneous_witness (blocks j) range.1 range.2 baseBad matchBad room
  have tagged := SteinerTaggedLayerSelection.of_classes (B j) A (not_not.mp hMatch)
    (fun b hb => uniform j b (hA hb)) (z := z) req
  obtain ⟨k,L,labels,count,sel,separate,matching,sizes,covers⟩ := tagged
  let D : Packing (Fin k) (J j) (Fin (n j)) C :=
    ⟨B j,A,L,labels,sel,matching,sizes⟩
  refine ⟨k,D,rfl,hA,?_,count,separate,covers⟩
  unfold Packing.Valid
  rw [Fintype.card_fin]
  exact ⟨le_of_not_gt hBase,by simpa only [D,count] using tagBound⟩


/-- The fixed host budget at the next affine order gives the requested
budget in terms of the target order. -/
theorem eventually_scaled_edgeBound (C L : ℕ) (C2 : 2 ≤ C) (L0 : 0 < L)
    {δ ε : ℝ} (δ0 : 0 < δ) (gap : 2*δ < ε) :
    ∀ᶠ m : ℕ in atTop,
      let n := C^Nat.clog C (L*m)
      L*m ≤ n ∧ ∀ {I : Type u} {J : Type v} (D : Packing I J (Fin n) C)
      (A : Finset (Packing.Tag I J)), D.EdgeBound δ A →
        ((D.host A).edgeSet.ncard : ℝ) ≤ (m:ℝ)^(3/2+ε : ℝ) := by
  have a0 : 0 ≤ (3/2:ℝ)+2*δ := by linarith only [δ0]
  have lt : (3/2:ℝ)+2*δ < (3/2:ℝ)+ε := by linarith only [gap]
  filter_upwards [SteinerAffineOrderScaling.eventually_scaled_power C L C2 L0 a0 lt]
    with m both
  refine ⟨both.1, ?_⟩
  intro I J D A bound
  unfold Packing.EdgeBound at bound
  rw [Fintype.card_fin] at bound
  exact bound.trans both.2

end SteinerFixedHostBudget
