import notes.Erdos559.SteinerInheritanceSampling

/-!
# Exposing the red cut before testing anchors

The edges of a cut and the edges from outside anchors to that cut are
disjoint. Conditioning on the first exposure allows a union bound over
all possible red subgraphs of the exposed cut.
-/

open Finset SimpleGraph FiniteBernoulli
open SteinerInheritancePairs SteinerInheritanceSampling
open scoped BigOperators Classical

namespace SteinerInheritanceConditioning

variable {E V : Type*}

theorem mass_union [DecidableEq E] (S T : Finset E) (apart : Disjoint S T)
    (A B : Finset E) (subA : A ⊆ S) (subB : B ⊆ T) (p : ℝ) :
    mass (S ∪ T) (A ∪ B) p = mass S A p * mass T B p := by
  have rest : (S ∪ T) \ (A ∪ B) = (S \ A) ∪ (T \ B) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨here | there,na,nb⟩
      · exact Or.inl ⟨here,na⟩
      · exact Or.inr ⟨there,nb⟩
    · rintro (⟨here,na⟩ | ⟨there,nb⟩)
      · exact ⟨Or.inl here,na,fun b => Finset.disjoint_left.mp apart here (subB b)⟩
      · exact ⟨Or.inr there,fun a => Finset.disjoint_left.mp apart (subA a) there,nb⟩
  unfold mass
  rw [Finset.card_union_of_disjoint (apart.mono subA subB),rest,
    Finset.card_union_of_disjoint (apart.mono Finset.sdiff_subset Finset.sdiff_subset),
    pow_add,pow_add]
  ring

theorem expose_then [DecidableEq E] (S T : Finset E) (apart : Disjoint S T) (p : ℝ)
    (P : Finset E → Finset E → Prop) :
    eventMass (S ∪ T) p (fun D => P (D ∩ S) (D ∩ T)) =
      ∑ A ∈ S.powerset, mass S A p * eventMass T p (P A) := by
  unfold eventMass
  rw [BlockPartition.powerset_sum_union S T apart]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  have subA := Finset.mem_powerset.mp hA
  have subB := Finset.mem_powerset.mp hB
  have recoverA : (A ∪ B) ∩ S = A := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun h => h.1.elim id
      (fun b => (Finset.disjoint_left.mp apart h.2 (subB b)).elim),fun a => ⟨Or.inl a,subA a⟩⟩
  have recoverB : (A ∪ B) ∩ T = B := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun h => h.1.elim
      (fun a => (Finset.disjoint_left.mp apart (subA a) h.2).elim) id,fun b => ⟨Or.inr b,subB b⟩⟩
  change (if P ((A ∪ B) ∩ S) ((A ∪ B) ∩ T) then mass (S ∪ T) (A ∪ B) p else 0) =
    mass S A p * (if P A B then mass T B p else 0)
  rw [recoverA,recoverB,mass_union S T apart A B subA subB]
  by_cases h : P A B <;> simp [h]

noncomputable def cut (U W : Finset V) : Finset (Sym2 V) :=
  (U ×ˢ W).image fun pair => s(pair.1,pair.2)

theorem cut_supported [Fintype V] {U W : Finset V} (disj : Disjoint U W) :
    cut U W ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he
  obtain ⟨⟨u,w⟩,inside,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hu,hw⟩ := Finset.mem_product.mp inside
  apply SimpleGraph.mem_edgeFinset.mpr
  change u ≠ w
  exact fun eq => Finset.disjoint_left.mp disj hu (eq.symm ▸ hw)

theorem exposure_outside_cut [Fintype V] {U W : Finset V} {i : V × V} (hi : i ∈ allPairs U W) :
    exposure Prod.fst Prod.snd U W i ⊆ (⊤ : SimpleGraph V).edgeFinset \ cut U W := by
  intro e he
  obtain ⟨a,ha,x,hx,eq⟩ := mem_exposure Prod.fst Prod.snd U W he
  have out := outside_disjoint hi
  refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
  · rw [← eq]
    apply SimpleGraph.mem_edgeFinset.mpr
    change a ≠ x
    exact fun eq => Finset.disjoint_left.mp out ha (eq.symm ▸ hx)
  · intro inside
    obtain ⟨⟨u,w⟩,huw,eq'⟩ := Finset.mem_image.mp inside
    obtain ⟨hu,hw⟩ := Finset.mem_product.mp huw
    rcases Sym2.eq_iff.mp (eq.trans eq'.symm) with direct | swap
    · exact Finset.disjoint_left.mp out ha (direct.1.symm ▸ Finset.mem_union.mpr (Or.inl hu))
    · exact Finset.disjoint_left.mp out ha (swap.1.symm ▸ Finset.mem_union.mpr (Or.inr hw))

set_option maxHeartbeats 850000 in
/-- Conditional witness bound for all regular red choices of a fixed
exposed cut with at most `budget` edges. The number of bad small subset
pairs is the sole sampling assumption on a regular red graph. -/
theorem conditional_inheritance [Fintype V] (U W : Finset V) (apart : Disjoint U W)
    (bad : Finset (Sym2 V) → Finset (Finset V × Finset V))
    (regular : Finset (Sym2 V) → Prop) (k l m budget : ℕ)
    (sizes : ∀ F, ∀ X ∈ bad F, X.1 ⊆ U ∧ X.2 ⊆ W ∧ X.1.card = k ∧ X.2.card = l)
    {p ρ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (ρ0 : 0 ≤ ρ)
    (small : ∀ F, regular F → ((bad F).card : ℝ)*p^(k+l) ≤ ρ) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D =>
      (D ∩ cut U W).card ≤ budget ∧
        ∃ F ⊆ D ∩ cut U W, regular F ∧ largeCover U W (bad F) m (D \ cut U W)) ≤
      (2:ℝ)^budget * (((Fintype.card V : ℝ)^2)*ρ)^(m+1) := by
  let S := cut U W
  let top := (⊤ : SimpleGraph V).edgeFinset
  let T := top \ S
  let rate := (((Fintype.card V : ℝ)^2)*ρ)^(m+1)
  have joined : S ∪ T = top := Finset.union_sdiff_of_subset (cut_supported apart)
  have disjointST : Disjoint S T := Finset.disjoint_left.mpr fun _ xS xT =>
    (Finset.mem_sdiff.mp xT).2 xS
  let event (A B : Finset (Sym2 V)) := A.card ≤ budget ∧
    ∃ F ⊆ A, regular F ∧ largeCover U W (bad F) m B
  have project (D : Finset (Sym2 V)) (inside : D ⊆ top) : D \ S = D ∩ T := by
    ext e
    simp only [T,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have convert : eventMass top p (fun D =>
      (D ∩ S).card ≤ budget ∧ ∃ F ⊆ D ∩ S, regular F ∧ largeCover U W (bad F) m (D \ S)) ≤
      eventMass top p (fun D => event (D ∩ S) (D ∩ T)) := by
    apply event_mono top p0 p1
    intro D inside h
    simpa only [event, project D inside] using h
  have conditional (A : Finset (Sym2 V)) :
      eventMass T p (event A) ≤ (2:ℝ)^budget * rate := by
    by_cases cap : A.card ≤ budget
    · let choices := A.powerset.filter regular
      have move : eventMass T p (event A) ≤ eventMass T p (fun D =>
          ∃ F ∈ choices, largeCover U W (bad F) m D) := by
        apply event_mono T p0 p1
        intro D _ h
        obtain ⟨F,sub,reg,fail⟩ := h.2
        exact ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,reg⟩,fail⟩
      have each (F : Finset (Sym2 V)) (h : F ∈ choices) :
          eventMass T p (largeCover U W (bad F) m) ≤ rate :=
        large_cover_tail T U W apart (fun _ hi => exposure_outside_cut hi)
          (bad F) k l m (sizes F) p0 p1 (small F (Finset.mem_filter.mp h).2)
      have count : choices.card ≤ 2^budget := calc
        _ ≤ A.powerset.card := Finset.card_le_card (Finset.filter_subset ..)
        _ = 2^A.card := Finset.card_powerset _
        _ ≤ _ := Nat.pow_le_pow_right (by decide) cap
      calc
        _ ≤ _ := move
        _ ≤ ∑ F ∈ choices, eventMass T p (largeCover U W (bad F) m) :=
          FiniteBernoulli.union_bound T p0 p1 _ _
        _ ≤ ∑ _F ∈ choices, rate := Finset.sum_le_sum each
        _ = (choices.card : ℝ)*rate := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    · unfold eventMass
      simp only [event,cap,false_and,if_false,Finset.sum_const_zero]
      positivity
  refine convert.trans ?_
  rw [← joined, expose_then S T disjointST p event]
  calc
    _ ≤ ∑ A ∈ S.powerset, mass S A p * ((2:ℝ)^budget * rate) :=
      Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (conditional A) (mass_nonneg _ _ p0 p1)
    _ = _ := by rw [← Finset.sum_mul, mass_sum,one_mul]

end SteinerInheritanceConditioning
