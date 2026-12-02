import notes.Erdos559.SteinerReserveGraph
import notes.Erdos559.SteinerLayerCoupling

/-!
# Reserve bounds under multiple-exposure coupling

The same reserve event applies to the actual union of thinned layers.
It is enough to check the Bernoulli graph obtained by keeping every
exposure, since removing exposed edges only lowers cut counts.
-/

open Finset SimpleGraph FiniteBernoulli SteinerMultipleExposure
open scoped BigOperators Classical

namespace SteinerReserveCoupling

theorem seen_event {I E : Type*} [DecidableEq I] [DecidableEq E]
    (L : Finset I) (U : Finset E) (q : ℝ) (P : Finset E → Prop) :
    eventMass (L ×ˢ U) q (fun S => P (seen S)) =
      eventMass U (1-(1-q)^L.card) P := by
  let J := U.powerset.filter P
  have within (S : Finset (I × E)) (hS : S ∈ (L ×ˢ U).powerset) : seen S ⊆ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp ((Finset.mem_powerset.mp hS) hz)).2
  calc
    _ = ∑ S ∈ (L ×ˢ U).powerset, ∑ H ∈ J,
        if seen S = H then mass (L ×ˢ U) S q else 0 := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_ite_eq]
      simp only [J, Finset.mem_filter, Finset.mem_powerset, within S hS, true_and]
    _ = ∑ H ∈ J, eventMass (L ×ˢ U) q (fun S => seen S = H) := by
      rw [Finset.sum_comm]
      unfold eventMass
      apply Finset.sum_congr rfl
      intro H _
      apply Finset.sum_congr rfl
      intro S _
      by_cases eq : seen S = H <;> simp only [eq, if_true, if_false]
    _ = ∑ H ∈ J, mass U H (1-(1-q)^L.card) := by
      apply Finset.sum_congr rfl
      intro H hh
      exact union_law L U H (Finset.mem_powerset.mp (Finset.mem_filter.mp hh).1) q
    _ = _ := by
      unfold eventMass
      exact Finset.sum_filter ..

variable {I J V : Type*} [Fintype V]

theorem good_subset {A B : Finset (Sym2 V)} {p K α : ℝ} (sub : A ⊆ B)
    (good : SteinerReserveGraph.Good p K α B) : SteinerReserveGraph.Good p K α A := by
  intro U W hu hw bad
  have graphs : fromEdgeSet (A : Set (Sym2 V)) ≤ fromEdgeSet (B : Set (Sym2 V)) :=
    SimpleGraph.fromEdgeSet_mono (fun _ hx => sub hx)
  have cut : ((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card ≤
      ((fromEdgeSet (B : Set (Sym2 V))).interedges U W).card := by
    apply Finset.card_le_card
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,e⟩ := (fromEdgeSet (A : Set (Sym2 V))).mk_mem_interedges_iff.mp he
    exact (fromEdgeSet (B : Set (Sym2 V))).mk_mem_interedges_iff.mpr ⟨hx,hy,graphs e⟩
  exact good U W hu hw (LT.lt.trans_le bad (by exact_mod_cast cut))

theorem thinned_failure (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V)
    {q K α : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 ≤ α)
    (budget : 6*(Real.log 4 + 1) ≤ K*α) :
    let U := (⊤ : SimpleGraph V).edgeFinset
    let p := 1-(1-q)^L.card
    eventMass (L ×ˢ U) q (fun S =>
      ¬ SteinerReserveGraph.Good p K α (seen (S ∩ SteinerLayerCoupling.eligible L labels W))) ≤
        Real.exp (-(Fintype.card V:ℝ)) := by
  let U := (⊤ : SimpleGraph V).edgeFinset
  let p := 1-(1-q)^L.card
  have p0 : 0 ≤ p := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith))
  have p1 : p ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hq1) _)
  have dominates : eventMass (L ×ˢ U) q (fun S =>
      ¬ SteinerReserveGraph.Good p K α (seen (S ∩ SteinerLayerCoupling.eligible L labels W))) ≤
      eventMass (L ×ˢ U) q (fun S => ¬ SteinerReserveGraph.Good p K α (seen S)) := by
    apply event_mono _ hq hq1
    intro S _ fails
    exact fun good => fails (good_subset (Finset.image_mono _ Finset.inter_subset_left) good)
  rw [seen_event L U q (fun E => ¬ SteinerReserveGraph.Good p K α E)] at dominates
  exact dominates.trans (SteinerReserveGraph.failure_mass U p0 p1 ha budget)

end SteinerReserveCoupling
