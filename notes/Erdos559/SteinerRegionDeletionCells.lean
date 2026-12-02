import notes.Erdos559.SteinerDeficientExtraction
import notes.Erdos559.SteinerTeamRegionCells
import notes.Erdos559.SteinerRegularityExtension

/-!
# Deletion-side regular cells in the base host

The team partition is extended to a whole-host partition for the
robust block event. Only the original region cells and their exceptional
pairs enter the deletion extraction. The density floor uses the relative
number of available blocks and is independent of the later partition size
and the uniform block size.
-/

open Finset SimpleGraph
open SteinerHostColourAssembly SteinerUniversalColourCases
open SteinerCut
open scoped Classical

namespace SteinerRegionDeletionCells

theorem density_budget (N C b present minBlocks s : ℕ) {α a₀ p τ M : ℝ}
    (N0 : 0 < N) (α0 : 0 ≤ α) (p0 : 0 ≤ p)
    (presentDensity : a₀*p*(N:ℝ)^2 ≤ (present:ℝ)*(C:ℝ)^2)
    (minimum : α*(present:ℝ)/32 ≤ minBlocks)
    (slice : (C:ℝ)*b ≤ (s:ℝ)*(400*(N:ℝ)))
    (floorDensity : τ*M ≤ α*a₀/(32*400^2)) :
    τ*p*((b:ℝ)*b)*M ≤ (minBlocks:ℝ)*(s:ℝ)^2 := by
  have n0 : (0:ℝ) < N := by exact_mod_cast N0
  have minScaled : (α*a₀/32)*p*(N:ℝ)^2 ≤ (minBlocks:ℝ)*(C:ℝ)^2 := calc
    _ = (α/32)*(a₀*p*(N:ℝ)^2) := by ring
    _ ≤ (α/32)*((present:ℝ)*(C:ℝ)^2) :=
      mul_le_mul_of_nonneg_left presentDensity (by positivity)
    _ = (α*(present:ℝ)/32)*(C:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right minimum (by positivity)
  have square := pow_le_pow_left₀
    (by positivity : 0 ≤ (C:ℝ)*b) slice 2
  have floorScaled : τ*M*400^2 ≤ α*a₀/32 := calc
    _ ≤ (α*a₀/(32*400^2))*400^2 := mul_le_mul_of_nonneg_right floorDensity (by norm_num)
    _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (400*(N:ℝ))^2 by positivity)
  calc
    _ = (τ*M*400^2)*(p*(N:ℝ)^2*(b:ℝ)^2) := by ring
    _ ≤ (α*a₀/32)*(p*(N:ℝ)^2*(b:ℝ)^2) :=
      mul_le_mul_of_nonneg_right floorScaled (by positivity)
    _ = ((α*a₀/32)*p*(N:ℝ)^2)*(b:ℝ)^2 := by ring
    _ ≤ ((minBlocks:ℝ)*(C:ℝ)^2)*(b:ℝ)^2 :=
      mul_le_mul_of_nonneg_right minScaled (by positivity)
    _ = (minBlocks:ℝ)*((C:ℝ)*b)^2 := by ring
    _ ≤ (minBlocks:ℝ)*((s:ℝ)*(400*(N:ℝ)))^2 :=
      mul_le_mul_of_nonneg_left square (by positivity)
    _ = _ := by ring

private theorem index_count_bounds (t old r : ℕ) {α β : ℝ}
    (many : 4*r+4 ≤ old) (relative : α*(t:ℝ) ≤ 2*(old:ℝ)) (small : β ≤ α/16) :
    let k := 3*old/4
    (k:ℝ)+β*(t:ℝ) ≤ old ∧ old+r ≤ 2*k := by
  let k := 3*old/4
  have bound : k*4 ≤ 3*old := Nat.div_mul_le_self _ _
  have boundR : (k:ℝ)*4 ≤ 3*(old:ℝ) := by exact_mod_cast bound
  have beta := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg t)
  constructor
  · linarith only [boundR,relative,beta,Nat.cast_nonneg (α:=ℝ) old]
  · omega

private theorem indexed_bad_budget (t bad multiplier : ℕ) {ε : ℝ}
    (t2 : 2 ≤ t) (few : (bad:ℝ) ≤ (ε/4)*(t:ℝ)^2)
    (small : (multiplier:ℝ)*ε ≤ 1) :
    multiplier*bad ≤ t.choose 2 := by
  have t1 : 1 ≤ t := by omega
  have two : (2:ℝ) ≤ t := by exact_mod_cast t2
  have raw : t.choose 2*2 = t*(t-1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq t 1
  have cast : (t.choose 2:ℝ)*2 = (t:ℝ)*((t:ℝ)-1) := by
    have castRaw := congrArg (fun n : ℕ => (n:ℝ)) raw
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub t1,Nat.cast_one] using castRaw
  have minor : (t:ℝ)^2/4 ≤ (t.choose 2:ℝ) := by
    nlinarith only [cast,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t)
      (sub_nonneg.mpr two)]
  have count : (multiplier:ℝ)*bad ≤ (t.choose 2:ℝ) := calc
    _ ≤ (multiplier:ℝ)*((ε/4)*(t:ℝ)^2) :=
      mul_le_mul_of_nonneg_left few (Nat.cast_nonneg _)
    _ = ((multiplier:ℝ)*ε)*((t:ℝ)^2/4) := by ring
    _ ≤ 1*((t:ℝ)^2/4) := mul_le_mul_of_nonneg_right small (by positivity)
    _ ≤ (t.choose 2:ℝ) := by simpa only [one_mul] using minor
  exact_mod_cast count

private theorem floor_slice_bounds (N C b t : ℕ) (t0 : 0 < t)
    (room : 400*(t:ℝ) ≤ C) (cover : (t:ℝ)*b ≤ N) :
    let s := ⌊(C:ℝ)/(200*(t:ℝ))⌋₊
    (s:ℝ) ≤ (C:ℝ)/(200*(t:ℝ)) ∧ (C:ℝ)*b ≤ (s:ℝ)*(400*(N:ℝ)) := by
  let x := (C:ℝ)/(200*(t:ℝ))
  let s := ⌊x⌋₊
  have tPos : (0:ℝ) < t := by exact_mod_cast t0
  have fit : 2 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < 200*(t:ℝ))).mpr
    linarith only [room]
  have upper : (s:ℝ) ≤ x := Nat.floor_le (by linarith only [fit])
  have lower : x/2 ≤ (s:ℝ) := by
    have r := Nat.lt_floor_add_one x
    linarith only [r,fit]
  have sLower : (C:ℝ) ≤ (s:ℝ)*(400*(t:ℝ)) := by
    have halfX : x/2 = (C:ℝ)/(400*(t:ℝ)) := by dsimp [x]; ring
    rw [halfX] at lower
    exact (div_le_iff₀ (by positivity : 0 < 400*(t:ℝ))).mp lower
  refine ⟨upper,?_⟩
  calc
    _ ≤ ((s:ℝ)*(400*(t:ℝ)))*(b:ℝ) :=
      mul_le_mul_of_nonneg_right sLower (Nat.cast_nonneg _)
    _ = ((s:ℝ)*400)*((t:ℝ)*b) := by ring
    _ ≤ ((s:ℝ)*400)*(N:ℝ) := mul_le_mul_of_nonneg_left cover (by positivity)
    _ = _ := by ring


variable {V I J : Type*}

set_option maxHeartbeats 360000 in
/-- The deletion-majority witness yields a dense regular base family in
the genuine opposite colour. The exceptional-block estimate is uniform
over the admissible partitions that may be chosen after the colouring. -/
theorem base_cells [Fintype V] [Nonempty V]
    (H red : SimpleGraph V) (redSub : red ≤ H) (region : Finset V) (missingColour : Bool)
    (W : J → Finset V) (blocks A : Finset J) (design : PairDesign W blocks)
    (subA : A ⊆ blocks) (baseSub : blockGraph W A ≤ H)
    (L : Finset I) (labels : I → Finset J)
    (activeLabels : L.biUnion labels ⊆ A)
    (labelApart : (L : Set I).PairwiseDisjoint labels)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint W)
    (C c r t₀ : ℕ) (C0 : 0 < C) (c2 : 2 ≤ c) (r2 : 2 ≤ r)
    (ramsey : (2*c+21).choose (2*c) ≤ r) (many : 4*r+4 ≤ t₀)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W j).card = C)
    {α γHost β ρ ε p μ τ a₀ : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (p0 : 0 < p)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) (μ0 : 0 < μ)
    (betaSmall : β ≤ α/16) (rhoSmall : ρ ≤ α/16)
    (regionSize : α*(Fintype.card V:ℝ) ≤ region.card)
    (room : 8*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α*(Fintype.card V:ℝ))
    (threshold : γHost ≤ (1/(2*(SparseRamseySlicing.cellBase ε t₀:ℝ)))*α)
    (width : 8*μ*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α)
    (window : ¬SteinerBothColourExtraction.WindowFails W p γHost A)
    (irregularSmall : ((2^(r+1)*r.choose 2:ℕ):ℝ)*ε ≤ 1)
    (spread : 16 ≤ β^2*(C:ℝ)*μ) (blockRoom : 400 ≤ (C:ℝ)*μ)
    (presentRoom : 1 ≤ α*((L.biUnion labels).card:ℝ)/32)
    (presentDensity : a₀*p*(Fintype.card V:ℝ)^2 ≤ ((L.biUnion labels).card:ℝ)*(C:ℝ)^2)
    (floorDensity : τ*((10^r*(2*c-1):ℕ):ℝ) ≤ α*a₀/(32*400^2))
    (robust : ∀ t (P : SteinerRobustSampling.AdmissibleParts V (Fin t) C β),
      (((L.biUnion labels) ∩ SteinerRobustSampling.exceptional W blocks P ρ).card:ℝ) ≤
        α*((L.biUnion labels).card:ℝ)/32) :
    ∃ b : ℕ, 0 < b ∧ μ*(Fintype.card V:ℝ) ≤ b ∧ b ≤ Fintype.card V ∧
      (SteinerDeficientExtraction.DeletionFamily (colourGraph H red region missingColour)
        (fun _ => W) L labels region α ρ C c →
        SteinerDeficientExtraction.DenseFamily (colourHost H red (!missingColour) ⊓ blockGraph W A)
          region b ε p (τ*p)) := by
  let G := blockGraph W A
  let R := colourHost H red (!missingColour) ⊓ G
  let N := Fintype.card V
  have N0 : 0 < N := Fintype.card_pos
  have Npos : (0:ℝ) < N := by exact_mod_cast N0
  have t₀pos : 0 < t₀ := by omega
  have upper (X Y : Finset V) (apart : Disjoint X Y)
      (xLarge : γHost*(N:ℝ) ≤ X.card) (yLarge : γHost*(N:ℝ) ≤ Y.card) :
      ((G.interedges X Y).card:ℝ) ≤ (1+γHost)*p*(X.card:ℝ)*Y.card := by
    have cap : ((G.interedges X Y).card:ℝ) ≤ (1+γHost)*p*((X.card:ℝ)*Y.card) :=
      le_of_not_gt fun fails => window ⟨X,Y,apart,xLarge,yLarge,Or.inr fails⟩
    exact cap.trans_eq (by ring)
  obtain ⟨T,bad,b,tLower,tUpper,b0,bLarge,inside,apart,remainder,_,few,regular⟩ :=
    SteinerTeamRegionCells.region_cells G R inf_le_right region t₀ t₀pos
      ε0 ε1 α0 α1 p0 μ0.le regionSize room threshold width upper
  have Tpos : 0 < T.card := t₀pos.trans_le tLower
  have Tne : T.Nonempty := Finset.card_pos.mp Tpos
  have bCap : b ≤ N := by
    obtain ⟨X,hX⟩ := Tne
    exact (inside X hX).2.symm.trans_le (Finset.card_le_univ X)
  let cap := N/b
  have capTimes : (cap:ℝ)*(b:ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N b
  have capMu : μ*(cap:ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ Npos
    calc
      _ = (cap:ℝ)*(μ*(N:ℝ)) := by ring
      _ ≤ (cap:ℝ)*(b:ℝ) := mul_le_mul_of_nonneg_left bLarge (Nat.cast_nonneg _)
      _ ≤ N := capTimes
      _ = _ := by ring
  have spread' : 16*(cap:ℝ) ≤ β^2*(C:ℝ) := calc
    _ ≤ (β^2*(C:ℝ)*μ)*(cap:ℝ) := mul_le_mul_of_nonneg_right spread (Nat.cast_nonneg _)
    _ = (β^2*(C:ℝ))*(μ*(cap:ℝ)) := by ring
    _ ≤ (β^2*(C:ℝ))*1 := mul_le_mul_of_nonneg_left capMu (by positivity)
    _ = _ := by ring
  obtain ⟨t,P,old,badIndex,all,_,oldCount,subOld,oldData,tCap,badSub,badCap,indexedRegular⟩ :=
    SteinerRegularityExtension.extend_and_index R region T bad b C b0 Tne apart
      (fun X h => (inside X h).2) (fun X h => (inside X h).1) β ε p spread' regular
  have coverR : (T.biUnion id).card = T.card*b := by
    rw [Finset.card_biUnion apart]
    exact Finset.sum_const_nat (fun X h => (inside X h).2)
  have regionCover : T.biUnion id ⊆ region :=
    Finset.biUnion_subset.mpr fun X h => (inside X h).1
  have split : ((region \ T.biUnion id).card:ℝ)+(T.card:ℝ)*(b:ℝ) = region.card := by
    exact_mod_cast coverR ▸ Finset.card_sdiff_add_card_eq_card regionCover
  have leftover : ((region \ T.biUnion id).card:ℝ) ≤ 4*(SparseRamseySlicing.cellBase ε t₀:ℝ) := by
    have card := (Nat.mod_lt region.card Tpos).le.trans tUpper
    exact_mod_cast remainder ▸ card
  have coverage : α*(N:ℝ) ≤ 2*(T.card:ℝ)*(b:ℝ) := by
    nlinarith only [split,leftover,room,regionSize]
  have pCount : P.cells.card = t := by simp [all]
  have pFits : (t:ℝ)*(b:ℝ) ≤ N :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast tCap) (Nat.cast_nonneg b)).trans capTimes
  have oldRelative : α*(t:ℝ) ≤ 2*(old.card:ℝ) := by
    have bPos : (0:ℝ) < b := by exact_mod_cast b0
    apply le_of_mul_le_mul_right _ bPos
    calc
      _ = α*((t:ℝ)*(b:ℝ)) := by ring
      _ ≤ α*(N:ℝ) := mul_le_mul_of_nonneg_left pFits α0.le
      _ ≤ _ := by rw [oldCount]; exact coverage
  have oldLarge : 4*r+4 ≤ old.card := many.trans (oldCount.symm ▸ tLower)
  let k := 3*old.card/4
  obtain ⟨kRoom,kMargin⟩ := index_count_bounds t old.card r oldLarge oldRelative betaSmall
  have badFew : (badIndex.card:ℝ) ≤ (ε/4)*(old.card:ℝ)^2 := by
    rw [oldCount]
    exact (by exact_mod_cast badCap : (badIndex.card:ℝ) ≤ bad.card).trans few
  have oldTwo : 2 ≤ old.card := by omega
  have irregular : (2^(r+1)*r.choose 2)*badIndex.card ≤ old.card.choose 2 :=
    indexed_bad_budget old.card badIndex.card _ oldTwo badFew irregularSmall
  have t0 : 0 < t := pCount ▸ P.positive
  have sRoom : (400:ℝ)*t ≤ C := calc
    _ ≤ 400*(cap:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast tCap) (by norm_num)
    _ ≤ ((C:ℝ)*μ)*(cap:ℝ) := mul_le_mul_of_nonneg_right blockRoom (Nat.cast_nonneg _)
    _ = (C:ℝ)*(μ*(cap:ℝ)) := by ring
    _ ≤ (C:ℝ)*1 := mul_le_mul_of_nonneg_left capMu (Nat.cast_nonneg _)
    _ = _ := by ring
  let s := ⌊(C:ℝ)/(200*(t:ℝ))⌋₊
  obtain ⟨sUpper,sLower⟩ := floor_slice_bounds N C b t t0 sRoom pFits
  let present := L.biUnion labels
  let available := α*(present.card:ℝ)/32
  let minBlocks := ⌈available⌉₊
  let maxBad := (present ∩ SteinerRobustSampling.exceptional W blocks P ρ).card
  have available0 : 0 ≤ available := by positivity
  have ceilUpper : (minBlocks:ℝ) ≤ available+1 := (Nat.ceil_lt_add_one available0).le
  have ceilLower : available ≤ (minBlocks:ℝ) := Nat.le_ceil _
  have minPos : 0 < minBlocks := Nat.ceil_pos.mpr (zero_lt_one.trans_le presentRoom)
  have maxBound : (maxBad:ℝ) ≤ available := robust t P
  have enough : ((minBlocks+maxBad:ℕ):ℝ) ≤ α/8*(present.card:ℝ) := by
    have existsRoom : 1 ≤ available := presentRoom
    rw [Nat.cast_add,show α/8*(present.card:ℝ)=4*available by dsimp [available]; ring]
    linarith only [ceilUpper,maxBound,existsRoom,available0]
  have rate := density_budget N C b present.card minBlocks s N0 α0.le p0.le
    presentDensity ceilLower sLower floorDensity
  refine ⟨b,b0,bLarge,bCap,?_⟩
  intro deletions
  refine SteinerDeficientExtraction.deletion_dense (t := t) (C := C) (c := c) (k := k) (r := r)
    (b := b) (minBlocks := minBlocks) (maxBad := maxBad) (β := β) (γ := α) (ρ := ρ)
    (ε := ε) (p := p) (τ := τ) H red redSub region missingColour W blocks A
    design subA baseSub L labels activeLabels labelApart matching size C0 c2 r2 α0.le rhoSmall
    deletions P old badIndex (le_refl maxBad) enough minPos subOld
    (fun i hi => (oldData i hi).1) (fun i hi => (oldData i hi).2) b0 ?_
    ramsey kMargin badSub irregular s ?_ rate indexedRegular
  · rw [pCount]
    exact kRoom
  · rw [pCount]
    exact sUpper

end SteinerRegionDeletionCells

