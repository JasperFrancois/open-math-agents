import notes.Erdos559.SteinerBernoulliMarkers
import notes.Erdos559.SteinerLayerThinning
import notes.Erdos559.SteinerRegularTrimming

/-!
# Disjoint candidate banks

Select each vertex-bank mark independently and keep a vertex only
when exactly one of its marks is selected. For every prescribed
candidate neighborhood and bank the number of retained vertices has
a Bernoulli count law. A finite union bound gives simultaneous supply
in all banks, as used in the path embedding.
-/

open Finset FiniteBernoulli SteinerBernoulliMarkers
open scoped BigOperators Classical

namespace SteinerCandidateBankSplit

variable {V K : Type*} [DecidableEq V] [DecidableEq K]

def row (B : Finset K) (x : V) : Finset (V × K) :=
  B.image (Prod.mk x)

theorem row_mem (B : Finset K) (x : V) (b : K) :
    (x,b) ∈ row B x ↔ b ∈ B := by simp [row]

theorem row_card (B : Finset K) (x : V) : (row B x).card = B.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

theorem rows_disjoint (U : Finset V) (B : Finset K) :
    (U : Set V).PairwiseDisjoint (row B) := by
  intro x _ y _ ne
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,f⟩ := Finset.mem_image.mp hy
  exact ne (congrArg Prod.fst (e.trans f.symm))

theorem rows_union (U : Finset V) (B : Finset K) :
    U.biUnion (row B) = U ×ˢ B := by
  ext ⟨x,b⟩
  simp [row]

noncomputable def bank (U : Finset V) (B : Finset K) (D : Finset (V × K)) (b : K) : Finset V :=
  marked U (row B) (fun x S => S = {(x,b)}) D

theorem mem_bank (U : Finset V) (B : Finset K) (D : Finset (V × K)) (b : K) {x : V} :
    x ∈ bank U B D b ↔ x ∈ U ∧ D ∩ row B x = {(x,b)} :=
  marked_iff U (row B) (fun x S => S = {(x,b)}) D

theorem banks_disjoint (U : Finset V) (B : Finset K) (D : Finset (V × K)) :
    Pairwise fun i j => Disjoint (bank U B D i) (bank U B D j) := by
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have e := (mem_bank U B D i).mp hi |>.2
  have f := (mem_bank U B D j).mp hj |>.2
  exact ne (congrArg Prod.snd (Finset.singleton_injective (e.symm.trans f)))

noncomputable def bankRate (B : Finset K) (p : ℝ) : ℝ :=
  p*(1-p)^(B.card-1)

theorem one_mark (B : Finset K) (p : ℝ) (x : V) {b : K} (hb : b ∈ B) :
    eventMass (row B x) p (fun D => D = {(x,b)}) = bankRate B p := by
  have inherited : ({(x,b)} : Finset (V × K)) ⊆ row B x :=
    Finset.singleton_subset_iff.mpr ((row_mem B x b).mpr hb)
  rw [SteinerLayerThinning.singleton_event, if_pos inherited, mass, bankRate,
    Finset.card_sdiff_of_subset inherited, row_card, Finset.card_singleton, pow_one]

/-- Every fixed candidate set has an exact Bernoulli law within a bank. -/
theorem candidate_law (U S : Finset V) (included : S ⊆ U) (B : Finset K)
    (p : ℝ) {b : K} (hb : b ∈ B) (P : Finset V → Prop) :
    eventMass (U ×ˢ B) p (fun D => P (S ∩ bank U B D b)) =
      eventMass S (bankRate B p) P := by
  have narrow (D : Finset (V × K)) : S ∩ bank U B D b = bank S B D b := by
    ext x
    simp only [Finset.mem_inter, mem_bank]
    tauto
  have includedRows : S.biUnion (row B) ⊆ U ×ˢ B := by
    rw [rows_union]
    exact Finset.product_subset_product included Finset.Subset.rfl
  have restriction (D : Finset (V × K)) :
      bank S B (D ∩ S.biUnion (row B)) b = bank S B D b :=
    marked_restrict S (row B) (fun x T => T = {(x,b)}) D
  calc
    _ = eventMass (U ×ˢ B) p (fun D => P (bank S B (D ∩ S.biUnion (row B)) b)) := by
      simp only [narrow, restriction]
    _ = eventMass (S.biUnion (row B)) p (fun D => P (bank S B D b)) :=
      BernoulliRestriction.restrict_event _ _ includedRows p (fun D => P (bank S B D b))
    _ = @eventMass V (Classical.decEq V) S (bankRate B p) P :=
      event_constant S (row B) (rows_disjoint S B) (fun x T => T = {(x,b)})
        p (bankRate B p) (fun x _ => one_mark B p x hb) P
    _ = _ := congrArg (fun d : DecidableEq V => @eventMass V d S (bankRate B p) P)
      (Subsingleton.elim _ _)

omit [DecidableEq K] in
theorem rate_bounds (B : Finset K) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    0 ≤ bankRate B p ∧ bankRate B p ≤ 1 := by
  have oneSub0 := sub_nonneg.mpr p1
  have oneSub1 : 1-p ≤ 1 := sub_le_self _ p0
  exact ⟨mul_nonneg p0 (pow_nonneg oneSub0 _),
    (mul_le_mul_of_nonneg_left (pow_le_one₀ oneSub0 oneSub1) p0).trans_eq (mul_one p) |>.trans p1⟩

/-- All candidate sets retain the specified lower fraction in every
bank whenever the summed finite failure bound is smaller than one. -/
theorem simultaneous (U : Finset V) (B : Finset K) (family : Finset (Finset V))
    (inside : ∀ S ∈ family, S ⊆ U)
    (L : ℕ) (large : ∀ S ∈ family, L ≤ S.card)
    {p δ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (budget : (family.card : ℝ) * B.card *
      (2 * Real.exp (-(δ^2*bankRate B p*L)/6)) < 1) :
    ∃ W : K → Finset V, Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ i, W i ⊆ U) ∧ ∀ S ∈ family, ∀ b ∈ B,
        (1-δ)*bankRate B p*(S.card : ℝ) ≤ ((S ∩ W b).card : ℝ) := by
  let r := bankRate B p
  let E := U ×ˢ B
  let P (x : Finset V × K) (D : Finset (V × K)) :=
    ((x.1 ∩ bank U B D x.2).card : ℝ) < (1-δ)*r*(x.1.card : ℝ)
  let N := 2*Real.exp (-(δ^2*r*L)/6)
  obtain ⟨r0,r1⟩ := rate_bounds B p0 p1
  have one (x : Finset V × K) (hx : x ∈ family ×ˢ B) :
      eventMass E p (P x) ≤ N := by
    obtain ⟨hS,hb⟩ := Finset.mem_product.mp hx
    dsimp [E,P]
    let low : Finset V → Prop := fun D => (D.card : ℝ) < (1-δ)*r*(x.1.card : ℝ)
    rw [candidate_law U x.1 (inside x.1 hS) B p hb low]
    have projected := event_mono x.1 r0 r1 (P := low) (Q := fun D =>
      SteinerDegreeConcentration.Irregular D.card x.1.card r δ)
      (fun D _ h => Or.inl h)
    refine projected.trans ((SteinerDegreeConcentration.count_tail x.1 r0 r1 δ0 δ1).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have cap : (L : ℝ) ≤ x.1.card := by exact_mod_cast large x.1 hS
    have mul := mul_le_mul_of_nonneg_left cap (mul_nonneg (sq_nonneg δ) r0)
    linarith only [mul]
  have failure : eventMass E p (fun D => ∃ x ∈ family ×ˢ B, P x D) < 1 := by
    refine (union_bound E p0 p1 _ P).trans_lt ?_
    have sum := Finset.sum_le_sum one
    refine sum.trans_lt ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, N, r] using budget
  have exists_sample : ∃ D ∈ E.powerset, ¬ ∃ x ∈ family ×ˢ B, P x D := by
    by_contra absent
    have all (D : Finset (V × K)) (hD : D ∈ E.powerset) :
        ∃ x ∈ family ×ˢ B, P x D := by
      by_contra missing
      exact absent ⟨D,hD,missing⟩
    have totalMass : eventMass E p (fun D => ∃ x ∈ family ×ˢ B, P x D) = 1 := by
      unfold eventMass
      calc
        _ = ∑ D ∈ E.powerset, mass E D p :=
          Finset.sum_congr rfl fun D hD => if_pos (all D hD)
        _ = _ := mass_sum E p
    rw [totalMass] at failure
    exact (lt_irrefl _ failure)
  obtain ⟨D,_,ok⟩ := exists_sample
  refine ⟨bank U B D, banks_disjoint U B D, ?_, ?_⟩
  · intro b x hx
    exact ((mem_bank U B D b).mp hx).1
  · intro S hS b hb
    exact le_of_not_gt (fun h => ok ⟨(S,b),Finset.mem_product.mpr ⟨hS,hb⟩,h⟩)

omit [DecidableEq K] in
theorem rate_inverse (B : Finset K) (nonempty : B.Nonempty) :
    1/(4*(B.card : ℝ)) ≤ bankRate B (1/(2*(B.card : ℝ))) := by
  let b := (B.card : ℝ)
  let q := 1/(2*b)
  have b1 : (1 : ℝ) ≤ b := by
    change (1 : ℝ) ≤ B.card
    exact_mod_cast (show 1 ≤ B.card from Finset.card_pos.mpr nonempty)
  have b0 : 0 < b := zero_lt_one.trans_le b1
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have q1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ (mul_pos (by norm_num) b0)).mpr
    linarith only [b1]
  have sub : ((B.card-1 : ℕ) : ℝ) ≤ b := by
    change ((B.card-1 : ℕ) : ℝ) ≤ (B.card : ℝ)
    exact_mod_cast Nat.sub_le B.card 1
  have rate := mul_le_mul_of_nonneg_right sub q0
  have eq : b*q = 1/2 := by dsimp [q]; field_simp
  rw [eq] at rate
  have bernoulli := one_add_mul_sub_le_pow (a := 1-q) (by linarith only [q1]) (B.card-1)
  have keep : (1/2 : ℝ) ≤ (1-q)^(B.card-1) := by linarith only [rate,bernoulli]
  change 1/(4*b) ≤ q*(1-q)^(B.card-1)
  calc
    _ = q*(1/2) := by dsimp [q]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left keep q0

/-- An explicit choice of the mark probability leaves at least one
eighth of an equal share of each candidate neighborhood in each bank. -/
theorem balanced (U : Finset V) (B : Finset K) (nonempty : B.Nonempty)
    (family : Finset (Finset V)) (inside : ∀ S ∈ family, S ⊆ U)
    (L : ℕ) (large : ∀ S ∈ family, L ≤ S.card)
    (budget : (family.card : ℝ) * B.card *
      (2 * Real.exp (-(L : ℝ)/(96*(B.card : ℝ)))) < 1) :
    ∃ W : K → Finset V, Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ i, W i ⊆ U) ∧ ∀ S ∈ family, ∀ b ∈ B,
        (S.card : ℝ)/(8*(B.card : ℝ)) ≤ ((S ∩ W b).card : ℝ) := by
  let b := (B.card : ℝ)
  let q := 1/(2*b)
  have b1 : (1 : ℝ) ≤ b := by
    change (1 : ℝ) ≤ B.card
    exact_mod_cast (show 1 ≤ B.card from Finset.card_pos.mpr nonempty)
  have b0 : 0 < b := zero_lt_one.trans_le b1
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have q1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ (mul_pos (by norm_num) b0)).mpr
    linarith only [b1]
  have r := rate_inverse B nonempty
  have exponent :
      -(((1/2 : ℝ)^2)*bankRate B q*L)/6 ≤ -(L : ℝ)/(96*b) := by
    have mul := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) L)
    have identity : -(1/(4*b)*(L : ℝ))/24 = -(L : ℝ)/(96*b) := by
      field_simp
      ring
    rw [← identity]
    linarith only [mul]
  have revised : (family.card : ℝ) * B.card *
      (2 * Real.exp (-(((1/2 : ℝ)^2)*bankRate B q*L)/6)) < 1 := by
    apply lt_of_le_of_lt _ budget
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)) (by positivity)
  obtain ⟨W,disjoint,within,hold⟩ := simultaneous U B family inside L large q0 q1
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) revised
  refine ⟨W,disjoint,within, fun S hS i hi => ?_⟩
  apply le_trans _ (hold S hS i hi)
  calc
    _ = (1-(1/2 : ℝ))*(1/(4*b))*(S.card : ℝ) := by
      change ((S.card : ℝ)/(8*b)) = _
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left r (by norm_num)) (Nat.cast_nonneg _)

/-- A single split keeps both the candidate sets and the prescribed
neighborhoods inside them large. The requests may repeat, and their
count is bounded by the number of candidate sets times the host order. -/
theorem split_neighborhoods {I : Type*} [DecidableEq I]
    (U : Finset V) (B : Finset K) (nonempty : B.Nonempty) (targets : Finset I)
    (G : SimpleGraph V) (candidate : I → Finset V) (needed : I → V → Prop)
    (inside : ∀ i ∈ targets, candidate i ⊆ U)
    (L : ℕ) (large : ∀ i ∈ targets, L ≤ (candidate i).card)
    (linksLarge : ∀ i ∈ targets, ∀ x ∈ U, needed i x →
      L ≤ (SteinerRegularTrimming.links G x (candidate i)).card)
    (budget : (targets.card : ℝ) * ((U.card : ℝ) + 1) * B.card *
      (2 * Real.exp (-(L : ℝ)/(96*(B.card : ℝ)))) < 1) :
    ∃ W : K → Finset V, Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ i, W i ⊆ U) ∧
      (∀ i ∈ targets, ∀ b ∈ B,
        ((candidate i).card : ℝ)/(8*(B.card : ℝ)) ≤ (((candidate i) ∩ W b).card : ℝ)) ∧
      ∀ i ∈ targets, ∀ x ∈ U, needed i x → ∀ b ∈ B,
        ((SteinerRegularTrimming.links G x (candidate i)).card : ℝ)/(8*(B.card : ℝ)) ≤
          ((SteinerRegularTrimming.links G x ((candidate i) ∩ W b)).card : ℝ) := by
  let tests := (targets ×ˢ U).filter fun pair => needed pair.1 pair.2
  let link (pair : I × V) := SteinerRegularTrimming.links G pair.2 (candidate pair.1)
  let family := targets.image candidate ∪ tests.image link
  have within (S : Finset V) (hS : S ∈ family) : S ⊆ U := by
    rcases Finset.mem_union.mp hS with a | b
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
      exact inside i hi
    · obtain ⟨pair,hPair,rfl⟩ := Finset.mem_image.mp b
      have h := (Finset.mem_product.mp (Finset.mem_filter.mp hPair).1).1
      exact (Finset.filter_subset ..).trans (inside pair.1 h)
  have size (S : Finset V) (hS : S ∈ family) : L ≤ S.card := by
    rcases Finset.mem_union.mp hS with a | b
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
      exact large i hi
    · obtain ⟨pair,hPair,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨both, wanted⟩ := Finset.mem_filter.mp hPair
      obtain ⟨hi,hx⟩ := Finset.mem_product.mp both
      exact linksLarge pair.1 hi pair.2 hx wanted
  have count : family.card ≤ targets.card * (U.card + 1) := calc
    _ ≤ (targets.image candidate).card + (tests.image link).card := Finset.card_union_le _ _
    _ ≤ targets.card + tests.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ targets.card + (targets ×ˢ U).card :=
      Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset ..)) _
    _ = _ := by rw [Finset.card_product, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have countR : (family.card : ℝ) ≤ targets.card * ((U.card : ℝ) + 1) := by exact_mod_cast count
  have revised : (family.card : ℝ)*B.card*(2*Real.exp (-(L : ℝ)/(96*(B.card : ℝ)))) < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right countR (Nat.cast_nonneg _))
      (by positivity)).trans_lt budget
  obtain ⟨W,apart,sub,bounds⟩ := balanced U B nonempty family within L size revised
  refine ⟨W,apart,sub,fun i hi b hb => ?_,fun i hi x hx asked b hb => ?_⟩
  · exact bounds _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem candidate hi))) b hb
  · have inTests : (i,x) ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hx⟩,asked⟩
    have result := bounds _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem link inTests))) b hb
    have eq : SteinerRegularTrimming.links G x ((candidate i) ∩ W b) =
        SteinerRegularTrimming.links G x (candidate i) ∩ W b := by
      ext y
      simp only [SteinerRegularTrimming.links,Finset.mem_filter,Finset.mem_inter]
      tauto
    rw [eq]
    exact result

end SteinerCandidateBankSplit
