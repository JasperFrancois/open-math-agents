import notes.Erdos559.SteinerAlignmentRates
import notes.Erdos559.SteinerDensifierInterface

/-!
# From aligned densifier groups to 21 dense partition cells

This uses the checked incidence estimates and quantitative Claim 6 to
remove the alignment hypothesis from the red-density deduction. The
initial regular cells and the simultaneous sampling event are inputs.
A small discarded remainder is allowed in the incidence count.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace SteinerDensifierAlignment
open SteinerDensifierAlternative SteinerDensifierIncidence SteinerAlignmentCount

variable {V I J : Type*}

set_option maxHeartbeats 600000 in
theorem aligned_cells_at [Fintype V] [Nonempty J]
    (W : I → J → Finset V) (labels : I → Finset J)
    (L G : Finset I) (subG : G⊆L) (major : L.card≤2*G.card)
    (A : Finset (I × Finset J)) (subA : A⊆SteinerLayerCoupling.cells L labels)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (W i))
    (B R : SimpleGraph V) (region : Finset V) (c s q r m : ℕ)
    (data : ↥G → Densifier B region c s q)
    (parents : ∀ i, ∀ P∈(data i).pool, ∃ j∈labels i.val, P⊆W i.val j)
    (counts : ∀ i j, ((data i).groups j).card=r)
    (T : Finset (Finset V)) (good : Finset (Finset (Finset V)))
    (nonempty : good.Nonempty) (valid : good⊆T.powersetCard 21)
    (cellApart : (T : Set (Finset V)).PairwiseDisjoint id)
    (cellSize : ∀ X∈T, X.card=m)
    (hm : 0 < m) (hs : 0 < s) (hq : 42 ≤ q)
    {α γ p : ℝ} (αp : 0<α) (γp : 0<γ) (hp : 0≤p) (hp1 : p≤1)
    (scale : (T.card:ℝ)*m=α*(Fintype.card V))
    (mass : (r:ℝ)*c=γ*(Fintype.card V))
    (classLoss : ∀ i j,
      ((((data i).groups j).biUnion id \ T.biUnion id).card:ℝ) ≤ (γ/(3*α))*T.card*m)
    (βsmall : γ/(3*α)≤1) (many : 42≤(γ/(3*α))*T.card)
    (miss : ((SteinerAlignmentRates.exceptional T good).card:ℝ) ≤
      ((γ/(3*α))*T.card/2)^21/(2*(Nat.factorial 21:ℝ)))
    (room : (SteinerBicliqueDensity.threshold s:ℝ) ≤ (c:ℝ)/(12*T.card))
    {βCut : ℝ} (cut_le : βCut ≤ γ/(3*α))
    (sample : SteinerDensifierRedSampling.GoodOutcome W L labels p βCut m A)
    (colored : ∀ i∈G, ∀ a b : Finset V, ∀ h∈labels i, ∀ l∈labels i,
      a ⊆ W i h → b ⊆ W i l → h≠l → (i,{h,l})∈A →
      ∀ x∈a,∀ y∈b,R.Adj x y ∨ B.Adj x y) :
    ∃ S∈good, S.card=21 ∧ ∀ X∈S, ∀ Y∈S, X≠Y →
      SteinerDensifierRed.paperLambda q γ α*βCut^2*SteinerUnionRate.unionRate L.card p/320 ≤
        SparsePairs.density (R ⊓ SteinerLayerCuts.graph W A) X Y := by
  let β := γ/(3*α)
  have βp : 0<β := div_pos γp (by positivity)
  let d := ⌊β*T.card⌋₊
  let b := ⌊1/β⌋₊
  have bpos : 0<b := (Nat.le_floor_iff' (by decide : (1:ℕ)≠0)).mpr
    (by
      rw [Nat.cast_one]
      exact (le_div_iff₀ βp).mpr (by simpa only [one_mul] using βsmall))
  have bcap : β*b≤1 := by
    have := (le_div_iff₀ βp).mp (Nat.floor_le (show 0≤1/β by positivity))
    simpa only [mul_comm] using this
  let zone (i : ↥G) (j : Fin q) := ((data i).groups j).biUnion id
  let allowed (i : ↥G) (j : Fin q) := T.filter fun X => β*m≤((X∩zone i j).card:ℝ)
  let Q (_ : ↥G) : Finset (Fin q) := Finset.univ
  have freq (i : ↥G) (j : Fin q) : d≤(allowed i j).card := by
    apply Nat.floor_le_of_le
    let Z := zone i j ∩ T.biUnion id
    have exactMass : (zone i j).card = r*c := by
      dsimp [zone]
      rw [SteinerDensifierAlternative.group_union_card,counts]
    have countZ : (zone i j).card = Z.card + (zone i j \ T.biUnion id).card :=
      (Finset.card_inter_add_card_sdiff _ _).symm
    have totalMass : 3*β*T.card*m = ((zone i j).card:ℝ) := calc
      _ = 3*β*((T.card:ℝ)*m) := by ring
      _ = γ*(Fintype.card V:ℝ) := by rw [scale]; dsimp [β]; field_simp
      _ = _ := by rw [exactMass,Nat.cast_mul,mass]
    have decomp : ((zone i j).card:ℝ) = Z.card+(zone i j \ T.biUnion id).card := by exact_mod_cast countZ
    have lower : 2*β*T.card*m ≤ (Z.card:ℝ) := by
      have wiped := classLoss i j
      change ((zone i j \ T.biUnion id).card:ℝ) ≤ β*T.card*m at wiped
      nlinarith only [totalMass,decomp,wiped]
    have eq : allowed i j = frequent T id Z (β*m) := by
      ext X
      simp only [allowed,frequent,Finset.mem_filter,id_eq]
      apply and_congr_right
      intro hx
      have sub : X ⊆ T.biUnion id := fun v hv => Finset.mem_biUnion.mpr ⟨X,hx,hv⟩
      have same : X∩zone i j = Z∩X := by
        ext v
        simp only [Z,Finset.mem_inter]
        exact ⟨fun h => ⟨⟨h.2,sub h.1⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
      rw [same]
    rw [eq]
    exact many_frequent T id Z cellApart Finset.inter_subset_right hm
      (fun X hX => (cellSize X hX).le) βp.le lower
  have cap (i : ↥G) (X : Finset V) (hX : X∈T) :
      (SteinerAlignmentRates.incident (Q i) (allowed i) X).card≤b := by
    by_cases zero : (SteinerAlignmentRates.incident (Q i) (allowed i) X).card=0
    · simp [zero]
    apply (Nat.le_floor_iff' zero).mpr
    have eq : SteinerAlignmentRates.incident (Q i) (allowed i) X =
        frequent (Q i) (zone i) X (β*X.card) := by
      ext j
      simp only [SteinerAlignmentRates.incident,allowed,frequent,Finset.mem_filter,hX,true_and,cellSize X hX]
    rw [eq]
    exact frequency_cap (Q i) (zone i) X
      (fun a _ b _ ne => SteinerDensifierInterface.covered_disjoint (data i) ne)
      (by rw [cellSize X hX]; exact hm) βp
  have LG : (Finset.univ : Finset ↥G).card=G.card := Finset.card_univ.trans (Fintype.card_coe _)
  have ratio : γ=3*α*β := by dsimp [β]; field_simp
  obtain ⟨S,hS,rich⟩ := SteinerAlignmentRates.claim6
    (Finset.univ : Finset ↥G) T good Q allowed q d b L.card nonempty valid (by rwa [LG])
    hq bpos αp βp ratio (Nat.lt_floor_add_one _).le many bcap miss
    (fun _ _ => by simp [Q]) (fun _ _ _ _ => Finset.filter_subset ..)
    (fun i _ j _ => freq i j) (fun i _ X hX => cap i X hX)
  let localL := SteinerAlignmentRates.niceLayers (Finset.univ : Finset ↥G) Q allowed good S
  let K := localL.image Subtype.val
  have Ksub : K⊆L := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact subG j.property
  have Klower : SteinerDensifierRed.paperLambda q γ α*(L.card:ℝ)/2 ≤ (K.card:ℝ) := by
    dsimp [K]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact rich
  obtain ⟨SinT,Ssize⟩ := Finset.mem_powersetCard.mp (valid hS)
  refine ⟨S,hS,Ssize,?_⟩
  intro X hx Y hy xy
  have tpos : 0<T.card := Finset.card_pos.mpr ⟨X,SinT hx⟩
  have clean : SteinerDensifierNiceLayer.GoodSample W L labels p βCut m A := by
    rintro ⟨i,hi,U,V,disj,qual,bad⟩
    exact sample.2 i hi U V disj qual bad
  apply SteinerDensifierRedUnion.red_density W A L K Ksub R X Y sample.1 (by decide)
    m hm (cellSize X (SinT hx)) (cellSize Y (SinT hy))
    (by unfold SteinerDensifierRed.paperLambda; positivity) hp hp1 Klower
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨E,_,e,works⟩ := SteinerAlignmentRates.witnesses (Finset.univ : Finset ↥G) Q allowed good S hj
  let a := e.symm ⟨X,hx⟩
  let b := e.symm ⟨Y,hy⟩
  have ne : a.val≠b.val := fun eq => xy (congrArg (fun z : ↥S => z.val) (e.symm.injective (Subtype.ext eq)))
  have fx : β*m≤((X∩zone j a.val).card:ℝ) := (Finset.mem_filter.mp
    (show X∈allowed j a.val by simpa only [a,Equiv.apply_symm_apply] using works a)).2
  have fy : β*m≤((Y∩zone j b.val).card:ℝ) := (Finset.mem_filter.mp
    (show Y∈allowed j b.val by simpa only [b,Equiv.apply_symm_apply] using works b)).2
  have nice := SteinerDensifierInterface.niceLayer (data j) W labels A j.val (parents j)
    R X Y a.val b.val ne (counts j) mass fx fy (colored j.val j.property)
  exact SteinerDensifierNiceLayer.nice_layer_cut_at W L labels matching A subA j.val
    (subG j.property) R X Y (cellApart (SinT hx) (SinT hy) xy)
    (cellSize X (SinT hx)) (cellSize Y (SinT hy)) tpos hs room αp γp.le rfl scale nice cut_le clean


/-- The paper's density constant when the partition and sampling thresholds agree. -/
theorem aligned_cells [Fintype V] [Nonempty J]
    (W : I → J → Finset V) (labels : I → Finset J)
    (L G : Finset I) (subG : G⊆L) (major : L.card≤2*G.card)
    (A : Finset (I × Finset J)) (subA : A⊆SteinerLayerCoupling.cells L labels)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (W i))
    (B R : SimpleGraph V) (region : Finset V) (c s q r m : ℕ)
    (data : ↥G → Densifier B region c s q)
    (parents : ∀ i, ∀ P∈(data i).pool, ∃ j∈labels i.val, P⊆W i.val j)
    (counts : ∀ i j, ((data i).groups j).card=r)
    (T : Finset (Finset V)) (good : Finset (Finset (Finset V)))
    (nonempty : good.Nonempty) (valid : good⊆T.powersetCard 21)
    (cellApart : (T : Set (Finset V)).PairwiseDisjoint id)
    (cellSize : ∀ X∈T, X.card=m)
    (hm : 0 < m) (hs : 0 < s) (hq : 42 ≤ q)
    {α γ p : ℝ} (αp : 0<α) (γp : 0<γ) (hp : 0≤p) (hp1 : p≤1)
    (scale : (T.card:ℝ)*m=α*(Fintype.card V))
    (mass : (r:ℝ)*c=γ*(Fintype.card V))
    (classLoss : ∀ i j,
      ((((data i).groups j).biUnion id \ T.biUnion id).card:ℝ) ≤ (γ/(3*α))*T.card*m)
    (βsmall : γ/(3*α)≤1) (many : 42≤(γ/(3*α))*T.card)
    (miss : ((SteinerAlignmentRates.exceptional T good).card:ℝ) ≤
      ((γ/(3*α))*T.card/2)^21/(2*(Nat.factorial 21:ℝ)))
    (room : (SteinerBicliqueDensity.threshold s:ℝ) ≤ (c:ℝ)/(12*T.card))
    (sample : SteinerDensifierRedSampling.GoodOutcome W L labels p (γ/(3*α)) m A)
    (colored : ∀ i∈G, ∀ a b : Finset V, ∀ h∈labels i, ∀ l∈labels i,
      a ⊆ W i h → b ⊆ W i l → h≠l → (i,{h,l})∈A →
      ∀ x∈a,∀ y∈b,R.Adj x y ∨ B.Adj x y) :
    ∃ S∈good, S.card=21 ∧ ∀ X∈S, ∀ Y∈S, X≠Y →
      SteinerDensifierRed.paperTau q γ α*SteinerUnionRate.unionRate L.card p ≤
        SparsePairs.density (R ⊓ SteinerLayerCuts.graph W A) X Y := by
  obtain ⟨S, hS, hsize, red⟩ := aligned_cells_at W labels L G subG major A subA matching
    B R region c s q r m data parents counts T good nonempty valid cellApart cellSize hm hs hq
    αp γp hp hp1 scale mass classLoss βsmall many miss room le_rfl sample colored
  exact ⟨S, hS, hsize, fun X hx Y hy xy =>
    (SteinerDensifierRed.paper_bound (Nat.cast_nonneg q) αp
      (SteinerDensifierRed.rate_nonneg L.card hp hp1)).trans (red X hx Y hy xy)⟩

end SteinerDensifierAlignment
