import notes.Erdos559.SteinerFixedHostBudget
import notes.Erdos559.SteinerDenseLayerEvents
import notes.Erdos559.SteinerHostColourAssembly
import notes.Erdos559.SteinerColourDependentSelection

/-!
Select one edge-budgeted layer activation with compatible sparse draws for
both colours of every colouring of the resulting fixed host.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerFixedHostBudget SteinerLayerCoupling SteinerLayerMultiplicity
open SteinerLayerUniformRates SteinerMultipleExposure SteinerUnionRate

namespace SteinerSelectedLayerHost

variable {I J V : Type*} [Fintype V] {C : ℕ}

structure GoodActivation (D : Packing I J V C) (δ γ β : ℝ) (m : ℕ)
    (mono : Finset (I × Finset J) → Prop) (A : Finset (I × Finset J)) : Prop where
  layer : SteinerDenseLayerEvents.Good (fun (_ : I) j => D.blocks j) D.layers D.labels
    (rate (Fintype.card V)) γ β m A
  monoGood : mono A
  budget : D.EdgeBound δ A

structure Draw (D : Packing I J V C) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (q ε γ μ : ℝ) (ambient : Finset (Sym2 V) → Prop)
    (S : Finset (I × Sym2 V)) : Prop where
  inside : S ⊆ D.layers ×ˢ (⊤ : SimpleGraph V).edgeFinset
  sameActivation : SteinerColourDependentSelection.activated
    (cells D.layers D.labels) (taggedPool (fun (_ : I) j => D.blocks j))
      (S ∩ eligible D.layers D.labels (fun (_ : I) j => D.blocks j)) = A
  ambientGood : ambient (seen S)
  transfer : ¬SteinerLayerRegularityTransfer.BadPair (fun (_ : I) j => D.blocks j) A R ε γ μ
    (unionRate D.layers.card (rate (Fintype.card V))) (unionRate D.layers.card q)
    (S ∩ eligible D.layers D.labels (fun (_ : I) j => D.blocks j))
  support : S ∩ eligible D.layers D.labels (fun (_ : I) j => D.blocks j) ⊆
    A.biUnion (taggedPool (fun (_ : I) j => D.blocks j))

def Compatible (D : Packing I J V C) (A : Finset (I × Finset J))
    (q ε γ μ : ℝ) (ambient : Finset (Sym2 V) → Prop) (red : SimpleGraph V)
    (S : Finset (I × Sym2 V) × Finset (I × Sym2 V)) : Prop :=
  Draw D A red q ε γ μ ambient S.1 ∧ Draw D A (D.host A \ red) q ε γ μ ambient S.2

set_option maxHeartbeats 2600000 in
theorem choose (D : Packing I J V C) (δ γUpper β : ℝ) (m : ℕ)
    (mono : Finset (I × Finset J) → Prop) (ambient : Finset (Sym2 V) → Prop)
    {q ε γ μ θ tail layerBound monoBound edgeBound ambientBound : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (θ0 : 0 < θ)
    (rate0 : 0 < rate (Fintype.card V)) (rate1 : rate (Fintype.card V) < 1)
    (activation : rate (Fintype.card V) = unionRate (C^2) q)
    (layerTail : SteinerDenseLayerEvents.failureMass (fun (_ : I) j => D.blocks j)
      D.layers D.labels (rate (Fintype.card V)) γUpper β m ≤ layerBound)
    (monoTail : eventMass D.activations (rate (Fintype.card V)) (fun A => ¬mono A) ≤ monoBound)
    (edgeTail : eventMass D.activations (rate (Fintype.card V)) (fun A => ¬D.EdgeBound δ A) ≤ edgeBound)
    (ambientTail : eventMass (⊤ : SimpleGraph V).edgeFinset (unionRate D.layers.card q)
      (fun A => ¬ambient A) ≤ ambientBound)
    (room : layerBound+monoBound+edgeBound+ambientBound/θ < 1) (slack : θ+tail < 1)
    (conditional : ∀ A ⊆ D.activations,
      ((repeatedEdges (fun (_ : I) j => D.blocks j) D.layers A).card:ℝ) ≤
        (Fintype.card V:ℝ)^(3/2:ℝ) →
      (∀ e : Sym2 V, (hits (fun (_ : I) j => D.blocks j) D.layers A e).card ≤ 5) →
      SteinerLayerRegularityTransfer.UpperUniform (fun (_ : I) j => D.blocks j) D.layers A
        (rate (Fintype.card V)) γUpper →
      ∀ R : SimpleGraph V, SteinerLayerRegularityTransfer.failureMass
        (fun (_ : I) j => D.blocks j) D.layers A R q ε γ μ ≤ tail) :
    ∃ A ⊆ D.activations, GoodActivation D δ γUpper β m mono A ∧
      ∀ red : SimpleGraph V, red ≤ D.host A →
        ∃ S, Compatible D A q ε γ μ ambient red S := by
  let W := fun (_ : I) j => D.blocks j
  let p := rate (Fintype.card V)
  let denseBad := fun A => ¬GoodActivation D δ γUpper β m mono A
  let layerFail := fun A => ¬SteinerDenseLayerEvents.Good W D.layers D.labels p γUpper β m A
  let monoFail := fun A => ¬mono A
  let edgeFail := fun A => ¬D.EdgeBound δ A
  have dominate : eventMass D.activations p denseBad ≤
      eventMass D.activations p (fun A => (layerFail A ∨ monoFail A) ∨ edgeFail A) := by
    apply event_mono _ rate0.le rate1.le
    intro A _ fail
    by_contra absent
    have lGood : ¬layerFail A := fun h => absent (Or.inl (Or.inl h))
    have mGood : ¬monoFail A := fun h => absent (Or.inl (Or.inr h))
    have eGood : ¬edgeFail A := fun h => absent (Or.inr h)
    exact fail ⟨not_not.mp lGood,not_not.mp mGood,not_not.mp eGood⟩
  have first := (event_or_le D.activations rate0.le rate1.le layerFail monoFail).trans
    (add_le_add layerTail monoTail)
  have combined := (dominate.trans
    (event_or_le D.activations rate0.le rate1.le (fun A => layerFail A ∨ monoFail A) edgeFail)).trans
    (add_le_add first edgeTail)
  have room' : eventMass (cells D.layers D.labels) p denseBad +
      eventMass (⊤ : SimpleGraph V).edgeFinset (unionRate D.layers.card q)
        (fun A => ¬ambient A)/θ < 1 :=
    (add_le_add combined (div_le_div_of_nonneg_right ambientTail θ0.le)).trans_lt room
  have conditional' (A : Finset (I × Finset J)) (inside : A ⊆ cells D.layers D.labels)
      (good : ¬denseBad A) (R : SimpleGraph V) (_ : R ≤ D.host A) :
      SteinerLayerRegularityTransfer.failureMass W D.layers A R q ε γ μ ≤ tail := by
    have h : GoodActivation D δ γUpper β m mono A := not_not.mp good
    exact conditional A inside h.layer.repeated h.layer.multiplicity h.layer.uniform R
  obtain ⟨A,inside,g,drawing⟩ := SteinerColourDependentSelection.select_layers
    W D.layers D.labels D.matching D.uniform q0 q1 θ0 rate0 rate1 activation
    denseBad (fun E => ¬ambient E) (fun A R => R ≤ D.host A) room' slack conditional'
  refine ⟨A,inside,not_not.mp g,?_⟩
  intro red authorised
  obtain ⟨Sr,SrIn,SrAct,SrFull,SrCut,SrSupport⟩ := drawing red authorised
  obtain ⟨Sb,SbIn,SbAct,SbFull,SbCut,SbSupport⟩ := drawing (D.host A \ red) sdiff_le
  exact ⟨(Sr,Sb),⟨SrIn,SrAct,not_not.mp SrFull,SrCut,SrSupport⟩,
    ⟨SbIn,SbAct,not_not.mp SbFull,SbCut,SbSupport⟩⟩

theorem ramsey_of_callbacks {F : Type} [Fintype F] [Nonempty V]
    (T : SimpleGraph F) (D : Packing I J V C) (m minimum coreSize largeSize : ℕ)
    (degree : ∀ v, T.degree v ≤ 3) (m1 : 1 ≤ m) (order : Fintype.card F ≤ m)
    (δ γUpper β : ℝ) (test : ℕ) (mono : Finset (I × Finset J) → Prop)
    (q ε γ μ : ℝ) (ambient : Finset (Sym2 V) → Prop)
    (selected : ∃ A ⊆ D.activations, GoodActivation D δ γUpper β test mono A ∧
      ∀ red : SimpleGraph V, red ≤ D.host A →
        ∃ S, Compatible D A q ε γ μ ambient red S)
    (extractors : ∀ A, A ⊆ D.activations → GoodActivation D δ γUpper β test mono A →
      SteinerHostColourAssembly.ColourExtractors (D.host A) m minimum coreSize largeSize
        (Compatible D A q ε γ μ ambient)) :
    ∃ A ⊆ D.activations, D.EdgeBound δ A ∧ ∀ red : SimpleGraph V, red ≤ D.host A →
      T.IsContained red ∨ T.IsContained (D.host A \ red) := by
  obtain ⟨A,inside,good,draws⟩ := selected
  exact ⟨A,inside,good.budget,SteinerHostColourAssembly.ramsey_of_extractors T
    (D.host A) m minimum coreSize largeSize degree m1 order
    (Compatible D A q ε γ μ ambient) draws (extractors A inside good)⟩

end SteinerSelectedLayerHost
