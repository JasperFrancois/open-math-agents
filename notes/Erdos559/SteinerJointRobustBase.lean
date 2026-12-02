import notes.Erdos559.SteinerJointBasePacking
import notes.Erdos559.SteinerRobustSampling
import notes.Erdos559.SteinerConditionalLaw
import notes.Erdos559.SteinerNestedCellAmbient
import notes.Erdos559.SteinerSparseAmbientRates

/-!
# Robustness of the joint first-stage base sample

Every admissible family of cells may be encoded by a colouring with
at most C active labels and one unused label. This controls the exact
exceptional-block set used by the deletion extraction.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open SteinerCut SteinerRobustSampling SteinerMatchingRates SteinerTaggedRateCalibration
open SteinerConditioning BlockThinning SteinerEdgePartition
open scoped Classical Topology

namespace SteinerJointRobustBase

variable {I V : Type*} [Fintype V] {C : ℕ} {β : ℝ}

private noncomputable def fibre (c : V → Option (Fin C)) (j : Fin C) : Finset V :=
  Finset.univ.filter fun v => c v = some j

private noncomputable def used (c : V → Option (Fin C)) : Finset (Fin C) :=
  Finset.univ.filter fun j => (fibre c j).Nonempty

private def Canonical (c : V → Option (Fin C)) (β : ℝ) : Prop :=
  0 < (used c).card ∧
    (∀ j ∈ used c, (Fintype.card V:ℝ) ≤ 2*(used c).card*(fibre c j).card) ∧
    16*((used c).card:ℝ) ≤ β^2*C

private noncomputable def canonicalParts (c : V → Option (Fin C))
    (ok : Canonical c β) : AdmissibleParts V (Fin C) C β where
  cells := used c
  part := fibre c
  disjoint := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact ne (Option.some.inj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  positive := ok.1
  balanced := ok.2.1
  parameters := ok.2.2

private theorem encode_parts {J : Type*} (P : AdmissibleParts V J C β)
    (N0 : 0 < Fintype.card V) (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    ∃ c : V → Option (Fin C), ∃ ok : Canonical c β,
      ∀ R : Finset V, GoodTrim (canonicalParts c ok) R ↔ GoodTrim P R := by
  have Ccap : P.cells.card ≤ C := by
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ β0 β1 2) (Nat.cast_nonneg (α := ℝ) C)
    exact_mod_cast (show (P.cells.card:ℝ) ≤ C by
      linarith only [P.parameters,H,Nat.cast_nonneg (α := ℝ) P.cells.card])
  let L : ↥P.cells ↪ Fin C :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P.cells)).toEmbedding.trans (Fin.castLEEmb Ccap)
  let locate (v : V) := ∃ i : ↥P.cells, v ∈ P.part i.val
  let c (v : V) : Option (Fin C) := if h : locate v then some (L (Classical.choose h)) else none
  have fibres (i : ↥P.cells) : fibre c (L i) = P.part i.val := by
    ext x
    simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro code
      by_cases existsCell : locate x
      · have mark : some (L (Classical.choose existsCell)) = some (L i) := by
          simpa only [c,dif_pos existsCell] using code
        have eq := L.injective (Option.some.inj mark)
        exact eq ▸ Classical.choose_spec existsCell
      · simp only [c,dif_neg existsCell,reduceCtorEq] at code
    · intro hx
      have existsCell : locate x := ⟨i,hx⟩
      have eq : Classical.choose existsCell = i := by
        by_contra ne
        have apart := P.disjoint (Classical.choose existsCell).property i.property
          (fun h => ne (Subtype.ext h))
        exact Finset.disjoint_left.mp apart (Classical.choose_spec existsCell) hx
      simp only [c,dif_pos existsCell,eq]
  have present (i : ↥P.cells) : (P.part i.val).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have zero : (P.part i.val).card = 0 := by omega
    have N0R : (0:ℝ) < Fintype.card V := by exact_mod_cast N0
    simpa only [zero,Nat.cast_zero,mul_zero,not_le.mpr N0R] using P.balanced i.val i.property
  have usedEq : used c = P.cells.attach.map L := by
    ext j
    constructor
    · intro live
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp live).2
      have marker : c x = some j := (Finset.mem_filter.mp hx).2
      by_cases existsCell : locate x
      · have eq : L (Classical.choose existsCell) = j := by
          exact Option.some.inj (by simpa only [c,dif_pos existsCell] using marker)
        exact Finset.mem_map.mpr ⟨Classical.choose existsCell,mem_attach _ _,eq⟩
      · simp only [c,dif_neg existsCell,reduceCtorEq] at marker
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fibres i).symm ▸ present i⟩
  have card : (used c).card = P.cells.card := by rw [usedEq,Finset.card_map,Finset.card_attach]
  have ok : Canonical c β := by
    refine ⟨card.symm ▸ P.positive,?_,card.symm ▸ P.parameters⟩
    intro j hj
    rw [usedEq] at hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [card,fibres]
    exact P.balanced i.val i.property
  refine ⟨c,ok,fun R => ?_⟩
  let fits (j : J) := (C:ℝ)/(200*(P.cells.card:ℝ)) ≤ ((R ∩ P.part j).card:ℝ)
  let fitsCode (j : Fin C) := (C:ℝ)/(200*((used c).card:ℝ)) ≤ ((R ∩ fibre c j).card:ℝ)
  have kept : (used c).filter fitsCode =
      (P.cells.attach.filter (fun i : ↥P.cells => fits i.val)).map L := by
    ext j
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨hj,hfits⟩
      rw [usedEq,Finset.mem_map] at hj
      obtain ⟨i,hi,rfl⟩ := hj
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,by
        simpa only [fitsCode,fits,card,fibres] using hfits⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hattach,hfits⟩ := Finset.mem_filter.mp hi
      refine ⟨?_,?_⟩
      · rw [usedEq]
        exact Finset.mem_map.mpr ⟨i,hattach,rfl⟩
      · simpa only [fitsCode,fits,card,fibres] using hfits
  have keptCard : ((used c).filter fitsCode).card = (P.cells.filter fits).card := by
    rw [kept,Finset.card_map]
    simpa only [Finset.card_map,Finset.card_attach] using
      congrArg Finset.card (Finset.filter_attach fits P.cells)
  change ((1-β)*((used c).card:ℝ) ≤ ((used c).filter fitsCode).card) ↔
    (1-β)*(P.cells.card:ℝ) ≤ (P.cells.filter fits).card
  rw [keptCard,card]

private noncomputable def codedExceptional (B : I → Finset V) (blocks : Finset I)
    (β ρ : ℝ) (c : V → Option (Fin C)) : Finset I :=
  if ok : Canonical c β then exceptional B blocks (canonicalParts c ok) ρ else ∅

/-- Failure means some admissible partition has too many exceptional
blocks in the selected sample. The threshold is global over all trims. -/
def Failure (B : I → Finset V) (blocks : Finset I)
    (C : ℕ) (β ρ p : ℝ) (A : Finset I) : Prop :=
  ∃ t : ℕ, ∃ P : AdmissibleParts V (Fin t) C β,
    2*p*β*blocks.card ≤ ((A ∩ exceptional B blocks P ρ).card:ℝ)

set_option maxHeartbeats 850000 in
theorem failure_mass (B : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (C2 : 2 ≤ C) (Cfit : C ≤ Fintype.card V) (uniform : ∀ i ∈ blocks, (B i).card = C)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) {ρ p : ℝ} (ρ0 : 0 ≤ ρ) (ρCap : ρ ≤ β/16)
    (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (threshold : 6*(Fintype.card V:ℝ)*(Real.log ((C:ℝ)+1)+1) ≤ p*β*blocks.card) :
    eventMass blocks p (Failure B blocks C β ρ p) ≤ Real.exp (-(Fintype.card V:ℝ)) := by
  let T (c : V → Option (Fin C)) := codedExceptional B blocks β ρ c
  let codes := (Finset.univ : Finset (V → Option (Fin C)))
  have count : codes.card = (C+1)^(Fintype.card V) := by
    simp only [codes,Finset.card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  have sub (c : V → Option (Fin C)) : T c ⊆ blocks := by
    unfold T codedExceptional
    split_ifs
    · exact Finset.filter_subset .. 
    · exact Finset.empty_subset _
  have small (c : V → Option (Fin C)) : ((T c).card:ℝ) ≤ β*blocks.card := by
    unfold T codedExceptional
    split_ifs with ok
    · exact exceptional_size B blocks design (canonicalParts c ok) C2 Cfit uniform hβ ρ0 ρCap
    · simpa only [Finset.card_empty,Nat.cast_zero] using
        mul_nonneg hβ.1.le (Nat.cast_nonneg (α := ℝ) blocks.card)
  have projects : eventMass blocks p (Failure B blocks C β ρ p) ≤
      eventMass blocks p (fun A => ∃ c ∈ codes, 2*p*β*blocks.card ≤ ((A ∩ T c).card:ℝ)) := by
    apply event_mono blocks p0 p1
    rintro A _ ⟨t,P,failed⟩
    obtain ⟨c,ok,same⟩ := encode_parts P (by omega) hβ.1.le hβ.2
    have sameSet : exceptional B blocks P ρ = T c := by
      unfold T codedExceptional
      rw [dif_pos ok]
      ext i
      unfold exceptional
      simp only [Finset.mem_filter,same]
    exact ⟨c,Finset.mem_univ _,sameSet ▸ failed⟩
  have byCode := BadBlockFamily.bad_family blocks codes T p0 p1
    (fun c _ => sub c) (fun c _ => small c)
  have decay := exp_decay codes.card (C+1) (Fintype.card V) (by omega) count.le
    (by simpa only [Nat.cast_add,Nat.cast_one] using threshold)
  exact projects.trans (by simpa only [neg_mul] using byCode.trans decay)

/-- Convert the joint robust event into the natural-number budget used by
the deletion extraction, also for subfamilies of the chosen base sample. -/
theorem exceptional_le (B : I → Finset V) (blocks A present : Finset I)
    (included : present ⊆ A) {ρ p : ℝ}
    (good : ¬Failure B blocks C β ρ p A)
    {t : ℕ} (P : AdmissibleParts V (Fin t) C β) :
    (present ∩ exceptional B blocks P ρ).card ≤ ⌊2*p*β*blocks.card⌋₊ := by
  have cap : ((A ∩ exceptional B blocks P ρ).card:ℝ) < 2*p*β*blocks.card := by
    exact lt_of_not_ge (fun bad => good ⟨t,P,bad⟩)
  have step : present ∩ exceptional B blocks P ρ ⊆ A ∩ exceptional B blocks P ρ :=
    fun i hi => Finset.mem_inter.mpr ⟨included (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩
  exact (Finset.card_le_card step).trans (Nat.le_floor cap.le)


/-- The probability exponent wins over the number of encoded partitions
as the host order grows at the base sampling rate. -/
theorem eventually_threshold (C : ℕ) (C2 : 2 ≤ C) {δ β : ℝ} (δ0 : 0 < δ) (β0 : 0 < β) :
    ∀ᶠ N : ℕ in atTop, C ≤ N ∧ ∀ {I : Type*}
        (B : I → Finset (Fin N)) (blocks : Finset I), PairDesign B blocks →
        (∀ i ∈ blocks, (B i).card = C) →
      6*(N:ℝ)*(Real.log ((C:ℝ)+1)+1) ≤ probability δ N*β*blocks.card := by
  let L := Real.log ((C:ℝ)+1)+1
  let c := (C.choose 2:ℝ)
  have c0 : 0 < c := by
    change (0:ℝ) < (C.choose 2:ℝ)
    exact_mod_cast Nat.choose_pos C2
  have pow0 : 0 < δ+1/2 := by linarith only [δ0]
  have atTopN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growth := ((tendsto_rpow_atTop pow0).comp atTopN).eventually_ge_atTop (24*c*L/β)
  filter_upwards [eventually_ge_atTop C,growth] with N CN growthN
  refine ⟨CN,?_⟩
  intro I B blocks design uniform
  let p := probability δ N
  have N2 := C2.trans CN
  have N0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have p0 : 0 ≤ p := by dsimp [p,probability]; positivity
  have E : p*(N:ℝ) = (N:ℝ)^(δ+1/2:ℝ) := by
    unfold p probability
    rw [show δ+1/2 = (δ-1/2)+1 by ring,Real.rpow_add_one N0.ne']
  change 24*c*L/β ≤ (N:ℝ)^(δ+1/2:ℝ) at growthN
  rw [←E] at growthN
  have low := mul_le_mul_of_nonneg_right ((div_le_iff₀ β0).mp growthN) N0.le
  have total := SteinerEdgeBudget.all_edges B blocks design
  have const : (∑ i ∈ blocks, (B i).card.choose 2) = blocks.card*C.choose 2 := by
    calc
      _ = ∑ _i ∈ blocks,C.choose 2 := Finset.sum_congr rfl (fun i hi => by rw [uniform i hi])
      _ = _ := by simp
  rw [const,Fintype.card_fin] at total
  have blocksN : (N:ℝ)^2 ≤ 4*((blocks.card:ℝ)*c) := by
    dsimp [c]
    exact_mod_cast ((SteinerLemma54.square_le_four_choose N N2).trans_eq
      (congrArg (fun x : ℕ => 4*x) total.symm))
  have target := mul_le_mul_of_nonneg_left blocksN (mul_nonneg p0 β0.le)
  change 6*(N:ℝ)*L ≤ p*β*blocks.card
  apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
  nlinarith only [target,low]

private noncomputable def activatedBlocks (B : I → Finset V) (blocks : Finset I)
    (D : Finset (Sym2 V)) : Finset I :=
  blocks.filter fun i => (D ∩ blockEdges B i).Nonempty

private theorem conditionalOutcome_zero_of_activation_ne (B : I → Finset V)
    (blocks A : Finset I) (sub : A ⊆ blocks) (D : Finset (Sym2 V))
    (different : activatedBlocks B blocks D ≠ A) (q : ℝ) :
    conditionalOutcome B blocks A D q = 0 := by
  by_cases includes : A ⊆ activatedBlocks B blocks D
  · have extra : ¬ activatedBlocks B blocks D ⊆ A :=
      fun reverse => different (Finset.Subset.antisymm reverse includes)
    obtain ⟨i,inside,notIn⟩ := Finset.not_subset.mp extra
    obtain ⟨hi,nonempty⟩ := Finset.mem_filter.mp inside
    have mem : i ∈ blocks \ A := Finset.mem_sdiff.mpr ⟨hi,notIn⟩
    unfold conditionalOutcome
    rw [Finset.prod_eq_zero mem (if_neg (Finset.nonempty_iff_ne_empty.mp nonempty)),mul_zero]
  · obtain ⟨i,hi,absent⟩ := Finset.not_subset.mp includes
    have empty : D ∩ blockEdges B i = ∅ := by
      exact Finset.not_nonempty_iff_eq_empty.mp (fun h => absent
        (Finset.mem_filter.mpr ⟨sub hi,h⟩))
    unfold conditionalOutcome
    rw [Finset.prod_eq_zero hi (by simp only [empty,condMass,if_true]),zero_mul]

/-- Recovering the activation from a conditional sample makes every
predicate on the original activation deterministic. -/
private theorem conditional_activation_or (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks)
    {p q : ℝ} (p0 : 0 < p) (law : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (P : Finset I → Prop) (Q : Finset (Sym2 V) → Prop) :
    conditionalBad B blocks A q (fun D => P (activatedBlocks B blocks D) ∨ Q D) =
      if P A then 1 else conditionalBad B blocks A q Q := by
  have same : conditionalBad B blocks A q (fun D => P (activatedBlocks B blocks D) ∨ Q D) =
      conditionalBad B blocks A q (fun D => P A ∨ Q D) := by
    unfold conditionalBad
    apply Finset.sum_congr rfl
    intro D _
    by_cases eq : activatedBlocks B blocks D = A
    · have guards : (P (activatedBlocks B blocks D) ∨ Q D) ↔ P A ∨ Q D := by rw [eq]
      exact congrArg (fun guard : Prop => @ite ℝ guard (Classical.propDecidable guard)
        (conditionalOutcome B blocks A D q) 0) (propext guards)
    · rw [conditionalOutcome_zero_of_activation_ne B blocks A sub D eq q]
      split_ifs <;> rfl
  rw [same]
  by_cases h : P A
  · have total := SteinerConditionalLaw.conditional_sum B blocks A design sub q
      (fun i hi => (law i (sub hi)).symm ▸ p0)
    simpa only [conditionalBad,h,true_or,if_true] using total
  · simp only [conditionalBad,h,false_or,if_false]

private theorem activation_eventMass (B : I → Finset V) (blocks : Finset I)
    (design : PairDesign B blocks) {p q : ℝ} (p0 : 0 < p)
    (law : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q) (P : Finset I → Prop) :
    eventMass (⊤ : SimpleGraph V).edgeFinset q (fun D => P (activatedBlocks B blocks D)) =
      eventMass blocks p P := by
  let Q (D : Finset (Sym2 V)) := P (activatedBlocks B blocks D) ∨ False
  have H := average_bad B blocks design p0 law Q
  have empty (A : Finset I) : conditionalBad B blocks A q (fun _ => False) = 0 := by
    simp [conditionalBad]
  calc
    _ = eventMass (⊤ : SimpleGraph V).edgeFinset q Q := by simp only [Q,or_false]
    _ = ∑ A ∈ blocks.powerset, mass blocks A p*conditionalBad B blocks A q Q := H.symm
    _ = _ := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro A hA
      rw [conditional_activation_or B blocks A design (Finset.mem_powerset.mp hA)
        p0 law P (fun _ => False),empty]
      by_cases good : P A <;> simp [good]


/-- The selected base simultaneously controls every admissible partition
and the union of two bad thinning events. -/
structure RobustWitness {I : Type*} {N : ℕ} (B : I → Finset (Fin N))
    (blocks : Finset I) (C z : ℕ) (δ p q γ η θ β ρ : ℝ)
    (leftBad rightBad : Finset (Sym2 (Fin N)) → Prop)
    extends SteinerJointBasePacking.Witness B blocks C z δ p q γ η θ
      (fun D => leftBad D ∨ rightBad D) where
  robust : ¬ Failure B blocks C β ρ p packing.selected

/-- Feed the robust event into the existing joint selector by recovering
the sampled base from the thinning. A conditional failure budget at
most one forces the robust event to hold on the selected base. -/
theorem choose {I : Type*} {N : ℕ} (B : I → Finset (Fin N))
    (blocks : Finset I) (design : PairDesign B blocks)
    {C z : ℕ} (C2 : 2 ≤ C) (N2 : 2 ≤ Fintype.card (Fin N))
    (uniform : ∀ i ∈ blocks, (B i).card = C)
    {δ p q γ η θ t β ρ robustBound : ℝ} (rate : p = probability δ (Fintype.card (Fin N)))
    (p0 : 0 < p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (γ0 : 0 < γ) (γ1 : γ ≤ 1) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (cuts : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card (Fin N):ℝ))
    (edges : 24*(C.choose 2:ℝ)*Real.log (Fintype.card (Fin N):ℝ)/γ^2 ≤
      p*(Fintype.card (Fin N):ℝ)^2)
    (degrees : 12*Real.log (Fintype.card (Fin N):ℝ) ≤ γ^2*p*
      (SteinerDegreeConcentration.replication (Fintype.card (Fin N)) C:ℝ))
    (tagFits : (z:ℝ) ≤ (1-η)*t) (tagCap : (z:ℝ) ≤ 2*(Fintype.card (Fin N):ℝ)*p/C)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (robustTail : eventMass blocks p (Failure B blocks C β ρ p) ≤ robustBound)
    (leftBad rightBad : Finset (Sym2 (Fin N)) → Prop)
    (room : 3*Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) +
      eventMass blocks p (fun A => ¬SteinerAlmostPerfect.HasClasses B A t η) +
      (robustBound + eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q leftBad +
        eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q rightBad)/θ < 1) :
    Nonempty (RobustWitness B blocks C z δ p q γ η θ β ρ leftBad rightBad) := by
  let E := (⊤ : SimpleGraph (Fin N)).edgeFinset
  let P := Failure B blocks C β ρ p
  let lifted (D : Finset (Sym2 (Fin N))) := P (activatedBlocks B blocks D)
  let ambient (D : Finset (Sym2 (Fin N))) := leftBad D ∨ rightBad D
  let bad (D : Finset (Sym2 (Fin N))) := lifted D ∨ ambient D
  have EEq (Q : Finset (Sym2 (Fin N)) → Prop) :
      (letI := Classical.decEq (Fin N)
       eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q Q) = eventMass E q Q :=
    congrArg (fun dec : DecidableEq (Fin N) => letI := dec
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q Q) (Subsingleton.elim _ _)
  have robustLift : eventMass E q lifted ≤ robustBound := by
    rw [←EEq]
    calc
      _ = eventMass blocks p P := activation_eventMass B blocks design p0 active P
      _ ≤ _ := robustTail
  have ambientTail : eventMass E q ambient ≤ eventMass E q leftBad + eventMass E q rightBad :=
    event_or_le E q0 q1 _ _
  have badTail : eventMass E q bad ≤ robustBound + eventMass E q leftBad + eventMass E q rightBad := by
    have H := (event_or_le E q0 q1 lifted ambient).trans (add_le_add robustLift ambientTail)
    linarith only [H]
  have budget := (div_le_div_of_nonneg_right badTail θ0.le)
  have room' : 3*Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) +
      eventMass blocks p (fun A => ¬SteinerAlmostPerfect.HasClasses B A t η) +
      eventMass E q bad/θ < 1 := by linarith only [room,budget]
  obtain ⟨w⟩ := SteinerJointBasePacking.choose B blocks design C2 N2 uniform rate
    p0 p1 q0 q1 γ0 γ1 θ0 cuts edges degrees tagFits tagCap active bad room'
  have conditional := w.conditional
  change conditionalBad B blocks w.packing.selected q
    (fun D => P (activatedBlocks B blocks D) ∨ ambient D) < θ at conditional
  rw [conditional_activation_or B blocks w.packing.selected design w.selected_sub p0 active P ambient]
    at conditional
  have robust : ¬ P w.packing.selected := by
    intro failed
    rw [if_pos failed] at conditional
    exact (not_lt_of_ge θ1) conditional
  rw [if_neg robust] at conditional
  exact ⟨⟨⟨w.k,w.packing,w.sameBlocks,w.selected_sub,w.valid,w.tagCount,w.separate,w.coverage,
    w.window,w.edges,w.degrees,conditional⟩,robust⟩⟩


theorem RobustWitness.conditional_bounds {I : Type*} {N : ℕ} {B : I → Finset (Fin N)}
    {blocks : Finset I} {C z : ℕ} {δ p q γ η θ β ρ : ℝ}
    {leftBad rightBad : Finset (Sym2 (Fin N)) → Prop}
    (w : RobustWitness B blocks C z δ p q γ η θ β ρ leftBad rightBad)
    (p0 : 0 < p) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q) :
    conditionalBad B blocks w.packing.selected q leftBad < θ ∧
      conditionalBad B blocks w.packing.selected q rightBad < θ := by
  have pos : ∀ i ∈ w.packing.selected, 0 < activeProb (blockEdges B i) q :=
    fun i hi => (active i (w.selected_sub hi)).symm ▸ p0
  exact ⟨(SteinerNestedCellAmbient.conditional_mono B blocks w.packing.selected q0 q1 pos
    (fun _ h => Or.inl h)).trans_lt w.conditional,
    (SteinerNestedCellAmbient.conditional_mono B blocks w.packing.selected q0 q1 pos
    (fun _ h => Or.inr h)).trans_lt w.conditional⟩

set_option maxHeartbeats 850000 in
/-- Uniform robust selection for any layer count that fits both the
matching supply and the host edge budget. -/
theorem eventually_choose (C : ℕ) (C2 : 2 ≤ C) {δ γ η θ β ρ : ℝ}
    (δ0 : 0 < δ) (δHalf : δ < 1/2) (γ0 : 0 < γ) (γ1 : γ ≤ 1)
    (η0 : 0 < η) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) (ρ0 : 0 ≤ ρ) (ρCap : ρ ≤ β/16)
    {I : ℕ → Type*} (n z : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j)))
    (blocks : ∀ j, Finset (I j)) (design : ∀ j, PairDesign (B j) (blocks j))
    (uniform : ∀ j i, i ∈ blocks j → ((B j) i).card = C) (grow : Tendsto n atTop atTop)
    (tagFits : ∀ᶠ j in atTop, ((z j):ℝ) ≤ (1-η)*expectedDegree C δ (n j))
    (tagCap : ∀ᶠ j in atTop, ((z j):ℝ) ≤ 2*(n j:ℝ)*probability δ (n j)/C)
    (leftBad rightBad : ∀ j, Finset (Sym2 (Fin (n j))) → Prop)
    (leftSmall : ∀ᶠ j in atTop, eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset
      (tagRate (C.choose 2) (probability δ (n j))) (leftBad j) ≤ θ/8)
    (rightSmall : ∀ᶠ j in atTop, eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset
      (tagRate (C.choose 2) (probability δ (n j))) (rightBad j) ≤ θ/8) :
    ∀ᶠ j in atTop,
      let p := probability δ (n j)
      let q := tagRate (C.choose 2) p
      Nonempty (RobustWitness (B j) (blocks j) C (z j) δ p q γ η θ β ρ (leftBad j) (rightBad j)) := by
  have matching := SteinerMatchingVerified.lemma513 C C2 δ0 δHalf η0 n B blocks design uniform grow
  have matchingSmall := matching.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have concentration := grow.eventually (SteinerJointBasePacking.eventually_thresholds C C2 δ0 γ0)
  have robustThreshold := grow.eventually (eventually_threshold C C2 δ0 hβ.1)
  have orderGrow : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have large := orderGrow.eventually_ge_atTop (8/θ)
  filter_upwards [matchingSmall,concentration,robustThreshold,large,grow.eventually_ge_atTop 24,
    tagFits,tagCap,leftSmall,rightSmall] with j matchTail thresholds robustRate largeN N24 fit cap left right
  let p := probability δ (n j)
  let q := tagRate (C.choose 2) p
  let t := expectedDegree C δ (n j)
  have n2 : 2 ≤ n j := by omega
  have pMem := SteinerBaseRateWindow.probability_mem_open n2 δHalf
  have qMem := SteinerBaseRateWindow.base_rate_mem (Nat.choose_pos C2) n2 δHalf
  have n24R : (24:ℝ) ≤ n j := by exact_mod_cast N24
  have n0 : (0:ℝ) < n j := by linarith only [n24R]
  have expLe : Real.exp (-(n j:ℝ)) ≤ 1/(n j:ℝ) := by
    have H : (n j:ℝ) ≤ Real.exp (n j:ℝ) := by linarith only [Real.add_one_le_exp (n j:ℝ)]
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le n0 H
  have inv : 1/(n j:ℝ) ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) n24R
  have expSmall : Real.exp (-(n j:ℝ)) ≤ θ/8 := expLe.trans (by
    apply (div_le_iff₀ n0).mpr
    change 8/θ ≤ (n j:ℝ) at largeN
    have h := (div_le_iff₀ θ0).mp largeN
    nlinarith only [h])
  have robustTail : eventMass (blocks j) p (Failure (B j) (blocks j) C β ρ p) ≤
      Real.exp (-(n j:ℝ)) := by
    have H := failure_mass (B j) (blocks j) (design j) C2
      (by simpa only [Fintype.card_fin] using robustRate.1) (uniform j) hβ ρ0 ρCap pMem.1.le pMem.2.le
      (by simpa only [Fintype.card_fin] using robustRate.2 (B j) (blocks j) (design j) (uniform j))
    simpa only [Fintype.card_fin] using H
  have e1 : (Real.exp (-(n j:ℝ)) + eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (leftBad j) +
      eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (rightBad j))/θ ≤ 3/8 := by
    apply (div_le_iff₀ θ0).mpr
    linarith only [expSmall,left,right]
  have e2 : eventMass (blocks j) p (fun A => ¬SteinerAlmostPerfect.HasClasses (B j) A t η)
      < 1/4 := matchTail
  have room : 3*Real.exp (-(n j:ℝ)) + 3/(n j:ℝ) +
      eventMass (blocks j) p (fun A => ¬SteinerAlmostPerfect.HasClasses (B j) A t η) +
      (Real.exp (-(n j:ℝ)) + eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (leftBad j) +
        eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (rightBad j))/θ < 1 := by
    rw [show (3:ℝ)/(n j:ℝ) = 3*(1/(n j:ℝ)) by ring]
    linarith only [e1,e2,expLe,inv]
  obtain ⟨cuts,edges,degrees⟩ := thresholds
  simpa only [Fintype.card_fin] using choose (B j) (blocks j) (design j) C2
    (by simpa only [Fintype.card_fin] using n2) (uniform j) (z := z j) (t := t)
    (by simp only [Fintype.card_fin]) pMem.1 pMem.2.le qMem.1.le qMem.2.le γ0 γ1 θ0 θ1
    (by simpa only [Fintype.card_fin] using cuts) (by simpa only [Fintype.card_fin] using edges)
    (by simpa only [Fintype.card_fin] using degrees) fit (by simpa only [Fintype.card_fin] using cap)
    (fun i hi => SteinerBaseRateWindow.exact_block_activation (B j) i C2 (uniform j i hi) pMem.2.le)
    robustTail (leftBad j) (rightBad j) (by simpa only [Fintype.card_fin] using room)

set_option maxHeartbeats 850000 in
/-- Choose both inheritance tolerances before fixing the block size,
host cut width, and matching parameters. The two ambient configurations
are imposed on the calibrated thinning of one robustly selected base. -/
theorem exists_tolerances_then_eventually_choose_good
    {δlo δ δhi : ℝ} (δlo0 : 0 < δlo) (lowerMargin : δlo < δ)
    (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2)
    {κl ξl ηl κr ξr ηr : ℝ} (κl0 : 0 < κl) (ξl0 : 0 < ξl)
    (ηl0 : 0 < ηl) (ηl1 : ηl ≤ 1) (κr0 : 0 < κr) (ξr0 : 0 < ξr)
    (ηr0 : 0 < ηr) (ηr1 : ηr ≤ 1) :
    ∃ εl > 0, ∃ εr > 0,
      ∀ (C : ℕ) (_C2 : 2 ≤ C) {γ η θ β ρ : ℝ},
        0 < γ → γ ≤ 1 → 0 < η → 0 < θ → θ ≤ 1 →
        β ∈ Set.Ioc (0:ℝ) 1 → 0 ≤ ρ → ρ ≤ β/16 →
      ∀ {I : ℕ → Type*} (n z : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j)))
        (blocks : ∀ j, Finset (I j)),
        (∀ j, PairDesign (B j) (blocks j)) →
        (∀ j i, i ∈ blocks j → ((B j) i).card = C) → Tendsto n atTop atTop →
        (∀ᶠ j in atTop, ((z j):ℝ) ≤ (1-η)*expectedDegree C δ (n j)) →
        (∀ᶠ j in atTop, ((z j):ℝ) ≤ 2*(n j:ℝ)*probability δ (n j)/C) →
      ∀ {γl al Kl αl sl γr ar Kr αr sr : ℝ},
        0 < γl → 0 < al → 0 ≤ αl → 6*(Real.log 4+1) ≤ Kl*αl → 0 < sl → sl ≤ 1 →
        0 < γr → 0 < ar → 0 ≤ αr → 6*(Real.log 4+1) ≤ Kr*αr → 0 < sr → sr ≤ 1 →
        ∀ᶠ j in atTop,
          let p := probability δ (n j)
          let q := tagRate (C.choose 2) p
          let r := SteinerInheritanceIntegerParameters.trialSize (n j) q
          Nonempty (RobustWitness (B j) (blocks j) C (z j) δ p q γ η θ β ρ
            (fun D => ¬SteinerSparseAmbient.Good D r
              (fun M => SteinerInheritanceCanonicalParameters.candidates κl M q)
              (SteinerInheritanceCanonicalParameters.cellSize ξl) γl εl ηl q Kl αl sl al)
            (fun D => ¬SteinerSparseAmbient.Good D r
              (fun M => SteinerInheritanceCanonicalParameters.candidates κr M q)
              (SteinerInheritanceCanonicalParameters.cellSize ξr) γr εr ηr q Kr αr sr ar)) := by
  obtain ⟨εl,εl0,left⟩ := SteinerSparseAmbientRates.exists_tolerance_on_window
    δlo0 δhiHalf κl0 ξl0 ηl0 ηl1
  obtain ⟨εr,εr0,right⟩ := SteinerSparseAmbientRates.exists_tolerance_on_window
    δlo0 δhiHalf κr0 ξr0 ηr0 ηr1
  refine ⟨εl,εl0,εr,εr0,?_⟩
  intro C C2 γ η θ β ρ γ0 γ1 η0 θ0 θ1 hβ ρ0 ρCap
  intro I n z B blocks design uniform grow tagFits tagCap
  intro γl al Kl αl sl γr ar Kr αr sr γl0 al0 αl0 reserveL sl0 sl1 γr0 ar0 αr0 reserveR sr0 sr1
  have window := SteinerBaseRateWindow.eventually_rate_window (Nat.choose_pos C2)
    lowerMargin upperMargin δhiHalf
  have error := SteinerSparseAmbientRates.error_eventually_lt (div_pos θ0 (by norm_num : (0:ℝ) < 8))
  apply eventually_choose C C2 (δlo0.trans lowerMargin) (upperMargin.trans δhiHalf)
    γ0 γ1 η0 θ0 θ1 hβ ρ0 ρCap n z B blocks design uniform grow tagFits tagCap
  · filter_upwards [grow.eventually (left γl0 al0 αl0 reserveL sl0 sl1),grow.eventually window,
      grow.eventually error] with j tail range bound
    exact (tail _ range.1 range.2).trans bound.le
  · filter_upwards [grow.eventually (right γr0 ar0 αr0 reserveR sr0 sr1),grow.eventually window,
      grow.eventually error] with j tail range bound
    exact (tail _ range.1 range.2).trans bound.le

/-- Specialize the two ambient tolerances to an already fixed host family. -/
theorem exists_tolerances_eventually_choose_good (C : ℕ) (C2 : 2 ≤ C)
    {δlo δ δhi γ η θ β ρ : ℝ} (δlo0 : 0 < δlo) (lowerMargin : δlo < δ)
    (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2)
    (γ0 : 0 < γ) (γ1 : γ ≤ 1) (η0 : 0 < η) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) (ρ0 : 0 ≤ ρ) (ρCap : ρ ≤ β/16)
    {κl ξl ηl κr ξr ηr : ℝ} (κl0 : 0 < κl) (ξl0 : 0 < ξl)
    (ηl0 : 0 < ηl) (ηl1 : ηl ≤ 1) (κr0 : 0 < κr) (ξr0 : 0 < ξr)
    (ηr0 : 0 < ηr) (ηr1 : ηr ≤ 1)
    {I : ℕ → Type*} (n z : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j)))
    (blocks : ∀ j, Finset (I j)) (design : ∀ j, PairDesign (B j) (blocks j))
    (uniform : ∀ j i, i ∈ blocks j → ((B j) i).card = C) (grow : Tendsto n atTop atTop)
    (tagFits : ∀ᶠ j in atTop, ((z j):ℝ) ≤ (1-η)*expectedDegree C δ (n j))
    (tagCap : ∀ᶠ j in atTop, ((z j):ℝ) ≤ 2*(n j:ℝ)*probability δ (n j)/C) :
    ∃ εl > 0, ∃ εr > 0,
      ∀ {γl al Kl αl sl γr ar Kr αr sr : ℝ},
        0 < γl → 0 < al → 0 ≤ αl → 6*(Real.log 4+1) ≤ Kl*αl → 0 < sl → sl ≤ 1 →
        0 < γr → 0 < ar → 0 ≤ αr → 6*(Real.log 4+1) ≤ Kr*αr → 0 < sr → sr ≤ 1 →
        ∀ᶠ j in atTop,
          let p := probability δ (n j)
          let q := tagRate (C.choose 2) p
          let r := SteinerInheritanceIntegerParameters.trialSize (n j) q
          Nonempty (RobustWitness (B j) (blocks j) C (z j) δ p q γ η θ β ρ
            (fun D => ¬SteinerSparseAmbient.Good D r
              (fun M => SteinerInheritanceCanonicalParameters.candidates κl M q)
              (SteinerInheritanceCanonicalParameters.cellSize ξl) γl εl ηl q Kl αl sl al)
            (fun D => ¬SteinerSparseAmbient.Good D r
              (fun M => SteinerInheritanceCanonicalParameters.candidates κr M q)
              (SteinerInheritanceCanonicalParameters.cellSize ξr) γr εr ηr q Kr αr sr ar)) := by
  obtain ⟨εl,εl0,εr,εr0,ordered⟩ := exists_tolerances_then_eventually_choose_good
    δlo0 lowerMargin upperMargin δhiHalf κl0 ξl0 ηl0 ηl1 κr0 ξr0 ηr0 ηr1
  refine ⟨εl,εl0,εr,εr0,?_⟩
  intro γl al Kl αl sl γr ar Kr αr sr γl0 al0 αl0 reserveL sl0 sl1 γr0 ar0 αr0 reserveR sr0 sr1
  exact ordered C C2 γ0 γ1 η0 θ0 θ1 hβ ρ0 ρCap n z B blocks design uniform grow tagFits tagCap
    γl0 al0 αl0 reserveL sl0 sl1 γr0 ar0 αr0 reserveR sr0 sr1

end SteinerJointRobustBase
