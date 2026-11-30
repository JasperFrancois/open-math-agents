import notes.Erdos559.SteinerConditionalLaw

/-!
# Union of independent edge exposures

In the multiple-exposure step used by Draganić and Petrova, *Size-Ramsey
numbers of graphs with maximum degree three*, Lemma 5.18
(https://arxiv.org/abs/2207.05048), the same potential edges can be tested
in several independent rounds. A selected pair `(i,e)` records the appearance
of edge `e` in round `i`. Forgetting the round yields an ordinary Bernoulli
subset of the edge pool with rate `1-(1-q)^L.card`.

Theorem `SteinerMultipleExposure.union_law` identifies the mass of each
particular seen edge set. The layer and edge pools may be empty; the
probability interpretation uses `0 ≤ q ≤ 1`.
-/

open Finset FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerMultipleExposure
variable {I E : Type*} [DecidableEq I] [DecidableEq E]

def seen (S : Finset (I × E)) : Finset E := S.image Prod.snd

def fibre (L : Finset I) (e : E) : Finset (I × E) := L ×ˢ {e}

theorem partition (L : Finset I) (U : Finset E) : U.biUnion (fibre L) = L ×ˢ U := by
  ext ⟨i,e⟩
  simp [fibre,and_comm]

omit [DecidableEq I] [DecidableEq E] in
theorem disjoint_fibres (L : Finset I) (U : Finset E) :
    (U : Set E).PairwiseDisjoint (fibre L) := by
  intro a _ b _ ne
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨i,e⟩ h₁ h₂
  have ea : e=a := Finset.mem_singleton.mp (Finset.mem_product.mp h₁).2
  have eb : e=b := Finset.mem_singleton.mp (Finset.mem_product.mp h₂).2
  exact ne (ea.symm.trans eb)

theorem seen_fibre (L : Finset I) (U : Finset E) (S : Finset (I × E)) (sub : S ⊆ L ×ˢ U)
    (e : E) : (S ∩ fibre L e).Nonempty ↔ e ∈ seen S := by
  constructor
  · rintro ⟨⟨i,a⟩,h⟩
    obtain ⟨inside,inFibre⟩ := Finset.mem_inter.mp h
    exact Finset.mem_image.mpr ⟨(i,a),inside,Finset.mem_singleton.mp (Finset.mem_product.mp inFibre).2⟩
  · intro h
    obtain ⟨⟨i,a⟩,inside,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(i,a),Finset.mem_inter.mpr ⟨inside,Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (sub inside)).1,Finset.mem_singleton_self _⟩⟩⟩

theorem seen_eq_iff (L : Finset I) (U H : Finset E) (S : Finset (I × E))
    (sub : S ⊆ L ×ˢ U) (target : H ⊆ U) :
    seen S = H ↔ ∀ e ∈ U, (S ∩ fibre L e).Nonempty ↔ e ∈ H := by
  have contained : seen S ⊆ U := by
    rintro e he
    obtain ⟨⟨i,x⟩,hi,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_product.mp (sub hi)).2
  constructor
  · intro eq e _
    rw [seen_fibre L U S sub,eq]
  · intro hit
    ext e
    by_cases h : e ∈ U
    · exact (seen_fibre L U S sub e).symm.trans (hit e h)
    · exact iff_of_false (fun he => h (contained he)) (fun he => h (target he))

/-- The probability that at least one potential trial is selected. -/
theorem sum_nonempty {X : Type*} [DecidableEq X] (S : Finset X) (q : ℝ) :
    ∑ D ∈ S.powerset, (if D.Nonempty then mass S D q else 0) = 1-(1-q)^S.card := by
  classical
  have h : ∑ D ∈ S.powerset, ((if D.Nonempty then mass S D q else 0) +
      (if D = ∅ then (1-q)^S.card else 0)) = 1 := by
    calc
      _ = ∑ D ∈ S.powerset,mass S D q := by
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases none : D = ∅
        · subst D; simp [mass]
        · simp only [if_pos (Finset.nonempty_iff_ne_empty.mpr none), if_neg none,add_zero]
      _ = _ := mass_sum S q
  rw [Finset.sum_add_distrib] at h
  have atom : ∑ D ∈ S.powerset, (if D = ∅ then (1-q)^S.card else 0) = (1-q)^S.card := by simp
  rw [atom] at h
  linarith

theorem union_law (L : Finset I) (U H : Finset E) (target : H ⊆ U) (q : ℝ) :
    eventMass (L ×ˢ U) q (fun S => seen S = H) = mass U H (1-(1-q)^L.card) := by
  classical
  let a := 1-(1-q)^L.card
  let localWeight (e : E) (D : Finset (I × E)) : ℝ :=
    if (D.Nonempty ↔ e ∈ H) then mass (fibre L e) D q else 0
  have localSum (e : E) : ∑ D ∈ (fibre L e).powerset, localWeight e D = if e ∈ H then a else 1-a := by
    have size : (fibre L e).card = L.card := by simp [fibre]
    by_cases he : e ∈ H
    · simpa [localWeight,he,a,size] using sum_nonempty (fibre L e) q
    · have value (D : Finset (I × E)) : localWeight e D = if D = ∅ then (1-q)^L.card else 0 := by
        by_cases hD : D = ∅
        · subst D; simp [localWeight,he,mass,size]
        · simp [localWeight,he,hD,Finset.nonempty_iff_ne_empty.mpr hD]
      simp only [value,if_neg he]
      simp [a]
  have factors (S : Finset (I × E)) (hS : S ⊆ L ×ˢ U) :
      (if seen S = H then mass (L ×ˢ U) S q else 0) =
        ∏ e ∈ U, localWeight e (S ∩ fibre L e) := by
    by_cases same : seen S = H
    · have yes := (seen_eq_iff L U H S hS target).mp same
      rw [if_pos same]
      symm
      calc
        _ = ∏ e ∈ U, mass (fibre L e) (S ∩ fibre L e) q :=
          Finset.prod_congr rfl fun e he => by simp only [localWeight,if_pos (yes e he)]
        _ = _ := by
          have sub' : S ⊆ U.biUnion (fibre L) := (partition L U).symm ▸ hS
          simpa only [partition] using mass_block_product U (fibre L) (disjoint_fibres L U) S sub' q
    · rw [if_neg same]
      have miss : ¬ ∀ e∈U, (S ∩ fibre L e).Nonempty ↔ e ∈ H :=
        fun all => same ((seen_eq_iff L U H S hS target).mpr all)
      push Not at miss
      obtain ⟨e,he,neq⟩ := miss
      symm
      apply Finset.prod_eq_zero he
      simp only [localWeight]
      split_ifs with agrees
      · rcases neq with ⟨nonempty,no⟩ | ⟨empty,yes⟩
        · exact (no (agrees.mp nonempty)).elim
        · exact ((agrees.mpr yes).ne_empty empty).elim
      · rfl
  have joined :
      eventMass (L ×ˢ U) q (fun S => seen S = H) =
      ∑ S ∈ (U.biUnion (fibre L)).powerset, ∏ e ∈ U, localWeight e (S ∩ fibre L e) := by
    unfold eventMass
    rw [partition]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    by_cases hit : seen S = H
    · simpa only [hit,if_true] using factors S (Finset.mem_powerset.mp hS)
    · simpa only [hit,if_false] using factors S (Finset.mem_powerset.mp hS)
  rw [joined,BlockPartition.partition_function U (fibre L) localWeight (disjoint_fibres L U)]
  simp_rw [localSum]
  have factor : (∏ e ∈ U, if e ∈ H then a else 1-a) =
      (∏ e ∈ U \ H, if e ∈ H then a else 1-a) * ∏ e ∈ H, if e ∈ H then a else 1-a :=
    (Finset.prod_sdiff (f := fun e => if e ∈ H then a else 1-a) target).symm
  have on : (∏ e ∈ H, if e ∈ H then a else 1-a) = a^H.card := by
    apply Finset.prod_eq_pow_card
    intro e he
    exact if_pos he
  have off : (∏ e ∈ U \ H, if e ∈ H then a else 1-a) = (1-a)^(U \ H).card := by
    apply Finset.prod_eq_pow_card
    intro e he
    exact if_neg (Finset.mem_sdiff.mp he).2
  rw [factor,on,off,mul_comm]
  rfl

end SteinerMultipleExposure
