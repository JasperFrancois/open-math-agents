import notes.Erdos559.SteinerInheritanceConditioning

/-!
# Simultaneous inheritance bounds conditional on a bad-subset estimate

Each large cut is exposed first. A binomial upper tail bounds its edge
count, and the independent-witness bound handles the possible red
subgraphs below the cutoff. The final union is over all eligible cuts.
-/

open Finset SimpleGraph FiniteBernoulli
open SteinerInheritancePairs SteinerInheritanceSampling SteinerInheritanceConditioning
open scoped BigOperators Classical

namespace SteinerInheritanceUniform

variable {V : Type*}

theorem cut_card (U W : Finset V) (apart : Disjoint U W) :
    (cut U W).card = U.card*W.card := by
  unfold cut
  rw [← Finset.card_product]
  apply Finset.card_image_of_injOn
  rintro ⟨u,v⟩ in1 ⟨x,y⟩ in2 eq
  rcases Sym2.eq_iff.mp eq with direct | swap
  · exact Prod.ext direct.1 direct.2
  · exact (Finset.disjoint_left.mp apart (Finset.mem_product.mp in1).1
      (swap.1.symm ▸ (Finset.mem_product.mp in2).2)).elim

theorem cut_budget_tail [Fintype V] (U W : Finset V) (apart : Disjoint U W)
    (budget : ℕ) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (enough : 2*p*(U.card:ℝ)*(W.card:ℝ) ≤ budget) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D => budget < (D ∩ cut U W).card) ≤
      Real.exp (-(p*(U.card:ℝ)*(W.card:ℝ))/6) := by
  let S := cut U W
  have restrict : eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D => budget < (D ∩ S).card) =
      eventMass S p (fun A => budget < A.card) :=
    BernoulliRestriction.restrict_event _ S (cut_supported apart) p (fun A => budget < A.card)
  rw [restrict]
  have hits : eventMass S p (fun A => budget < A.card) ≤
      eventMass S p (fun A => (1+(1:ℝ))*p*(∑ _i ∈ S, (1:ℝ)) ≤ ∑ _i ∈ A, (1:ℝ)) := by
    apply event_mono S p0 p1
    intro A _ h
    have grow : (budget : ℝ) ≤ A.card := by exact_mod_cast h.le
    have size : (S.card : ℝ) = (U.card : ℝ)*W.card := by exact_mod_cast cut_card U W apart
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,show (1:ℝ)+1=2 by norm_num]
    rw [size]
    exact (by linarith only [enough,grow] : 2*p*((U.card:ℝ)*(W.card:ℝ)) ≤ A.card)
  rw [event_upperMass] at hits
  have tail := RamseyWeightedChernoff.bernoulli_upper_tail S (fun _ => (1:ℝ)) p0 p1
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl (show (0:ℝ) < 1 by norm_num) (fun _ _ => by norm_num)
  refine (hits.trans tail).trans_eq ?_
  have size : (S.card : ℝ) = (U.card : ℝ)*W.card := by exact_mod_cast cut_card U W apart
  simp only [one_pow,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,size]
  congr 1
  ring

theorem fixed_cut_tail [Fintype V] (U W : Finset V) (apart : Disjoint U W)
    (bad : Finset (Sym2 V) → Finset (Finset V × Finset V))
    (regular : Finset (Sym2 V) → Prop) (k l m budget : ℕ)
    (sizes : ∀ F, ∀ X ∈ bad F, X.1 ⊆ U ∧ X.2 ⊆ W ∧ X.1.card = k ∧ X.2.card = l)
    {p ρ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (ρ0 : 0 ≤ ρ)
    (enough : 2*p*(U.card:ℝ)*(W.card:ℝ) ≤ budget)
    (small : ∀ F, regular F → ((bad F).card : ℝ)*p^(k+l) ≤ ρ) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D =>
      ∃ F ⊆ D ∩ cut U W, regular F ∧ largeCover U W (bad F) m (D \ cut U W)) ≤
      Real.exp (-(p*(U.card:ℝ)*(W.card:ℝ))/6) + (2:ℝ)^budget*((((Fintype.card V : ℝ)^2)*ρ)^(m+1)) := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  let failure (D : Finset (Sym2 V)) := ∃ F ⊆ D ∩ cut U W, regular F ∧
    largeCover U W (bad F) m (D \ cut U W)
  let over (D : Finset (Sym2 V)) := budget < (D ∩ cut U W).card
  let under (D : Finset (Sym2 V)) := (D ∩ cut U W).card ≤ budget ∧ failure D
  have Dsplit : eventMass E p failure ≤ eventMass E p (fun D => over D ∨ under D) := by
    apply event_mono E p0 p1
    intro D _ fail
    by_cases cap : (D ∩ cut U W).card ≤ budget
    · exact Or.inr ⟨cap,fail⟩
    · exact Or.inl (lt_of_not_ge cap)
  exact (Dsplit.trans (event_or_le E p0 p1 over under)).trans
    (add_le_add (cut_budget_tail U W apart budget p0 p1 enough)
      (conditional_inheritance U W apart bad regular k l m budget sizes p0 p1 ρ0 small))

set_option maxHeartbeats 850000 in
theorem all_large_cuts [Fintype V]
    (bad : Finset V → Finset V → Finset (Sym2 V) → Finset (Finset V × Finset V))
    (regular : Finset V → Finset V → Finset (Sym2 V) → Prop) (k l m budget : ℕ)
    (sizes : ∀ U W F, ∀ X ∈ bad U W F, X.1 ⊆ U ∧ X.2 ⊆ W ∧ X.1.card = k ∧ X.2.card = l)
    {p ρ γ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (ρ0 : 0 ≤ ρ) (γ0 : 0 ≤ γ)
    (enough : 2*p*(Fintype.card V : ℝ)^2 ≤ budget)
    (small : ∀ U W F, regular U W F → ((bad U W F).card : ℝ)*p^(k+l) ≤ ρ) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D =>
      ∃ U W : Finset V, Disjoint U W ∧ γ*(Fintype.card V : ℝ) ≤ U.card ∧
        γ*(Fintype.card V : ℝ) ≤ W.card ∧
        ∃ F ⊆ D ∩ cut U W, regular U W F ∧ largeCover U W (bad U W F) m (D \ cut U W)) ≤
      (4:ℝ)^(Fintype.card V) *
        (Real.exp (-(p*(γ*(Fintype.card V : ℝ))^2)/6) +
          (2:ℝ)^budget*((((Fintype.card V : ℝ)^2)*ρ)^(m+1))) := by
  let N := Fintype.card V
  let E := (⊤ : SimpleGraph V).edgeFinset
  let J := (Finset.univ : Finset (Finset V × Finset V)).filter fun pair =>
    Disjoint pair.1 pair.2 ∧ γ*(N:ℝ) ≤ pair.1.card ∧ γ*(N:ℝ) ≤ pair.2.card
  let failure (pair : Finset V × Finset V) (D : Finset (Sym2 V)) :=
    ∃ F ⊆ D ∩ cut pair.1 pair.2,
      regular pair.1 pair.2 F ∧ largeCover pair.1 pair.2 (bad pair.1 pair.2 F) m (D \ cut pair.1 pair.2)
  let tail := Real.exp (-(p*(γ*(N:ℝ))^2)/6) +
    (2:ℝ)^budget*((((N:ℝ)^2)*ρ)^(m+1))
  have project : eventMass E p (fun D =>
      ∃ U W : Finset V, Disjoint U W ∧ γ*(N:ℝ) ≤ U.card ∧ γ*(N:ℝ) ≤ W.card ∧ failure (U,W) D) ≤
      eventMass E p (fun D => ∃ j ∈ J, failure j D) := by
    apply event_mono E p0 p1
    rintro D _ ⟨U,W,apart,hU,hW,failed⟩
    exact ⟨(U,W),Finset.mem_filter.mpr ⟨Finset.mem_univ _,apart,hU,hW⟩,failed⟩
  have each (j : Finset V × Finset V) (hj : j ∈ J) : eventMass E p (failure j) ≤ tail := by
    obtain ⟨d,hU,hW⟩ := (Finset.mem_filter.mp hj).2
    have n0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
    have cap (S : Finset V) : (S.card : ℝ) ≤ N := by exact_mod_cast Finset.card_le_univ S
    have upper := mul_le_mul (cap j.1) (cap j.2) (Nat.cast_nonneg _) n0
    have scale := mul_le_mul_of_nonneg_left upper (show 0 ≤ 2*p by positivity)
    have budgetFit : 2*p*(j.1.card:ℝ)*(j.2.card:ℝ) ≤ budget := by
      exact (by nlinarith only [scale,enough])
    have prob := fixed_cut_tail j.1 j.2 d (bad j.1 j.2) (regular j.1 j.2) k l m budget
      (sizes j.1 j.2) p0 p1 ρ0 budgetFit (small j.1 j.2)
    refine prob.trans (add_le_add (Real.exp_le_exp.mpr ?_) le_rfl)
    have growing := mul_le_mul hU hW (mul_nonneg γ0 n0) (Nat.cast_nonneg _)
    have gain := mul_le_mul_of_nonneg_left growing p0
    nlinarith only [gain]
  have count : J.card ≤ 4^N := by
    refine (Finset.card_le_card (Finset.filter_subset ..)).trans_eq ?_
    simp [Fintype.card_prod,Fintype.card_finset,N,← mul_pow]
  calc
    _ ≤ _ := project
    _ ≤ ∑ j ∈ J, eventMass E p (failure j) := FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _j ∈ J, tail := Finset.sum_le_sum each
    _ = (J.card : ℝ)*tail := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by dsimp [tail]; positivity)

end SteinerInheritanceUniform
