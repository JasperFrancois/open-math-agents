import notes.Erdos559.SteinerDegreeConcentration
import notes.Erdos559.SteinerConditioning

/-!
# Simultaneous selection of the first-stage graph

Cut upper-uniformity, a total edge budget, nearly equal block degrees and a
bound on a conditional thinning error hold for one first-stage outcome, under
explicit finite inequalities. This instantiates the finite averaging step
before Definition 5.14 in Draganić–Petrova. The stated properties do not
assume the sparse regularity or hypergraph edge-colouring theorem.
-/

open Finset SimpleGraph
open scoped Classical
namespace SteinerBaseSelection
open FiniteBernoulli SteinerCut

theorem event_union {I : Type*} [DecidableEq I] (s : Finset I) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (P Q : Finset I → Prop) :
    eventMass s p (fun A => P A ∨ Q A) ≤ eventMass s p P + eventMass s p Q := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  have hm := mass_nonneg s A hp hp1
  by_cases h : P A <;> by_cases k : Q A <;> simp [h,k,hm]

variable {I V : Type*} [Fintype V]

def CutFails (B : I → Finset V) (p γ : ℝ) (A : Finset I) : Prop :=
  ∃ U W : Finset V, Disjoint U W ∧ γ*(Fintype.card V:ℝ) ≤ U.card ∧
    γ*(Fintype.card V:ℝ) ≤ W.card ∧ SteinerUpperUniform.BadCut B p γ U W A

def EdgesFail (B : I → Finset V) (p γ : ℝ) (A : Finset I) : Prop :=
  (1+γ)*p*((Fintype.card V).choose 2:ℝ) < ((blockGraph B A).edgeSet.ncard:ℝ)

def DegreesFail (B : I → Finset V) (C : ℕ) (p γ : ℝ) (A : Finset I) : Prop :=
  ∃ v : V, SteinerDegreeConcentration.Irregular (SteinerDegreeConcentration.through B A v).card
    (SteinerDegreeConcentration.replication (Fintype.card V) C) p γ

theorem base_error (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2≤C) (hn : 2 ≤ Fintype.card V) (uniform : ∀ i ∈ s, (B i).card=C)
    {p γ : ℝ} (hp : 0≤p) (hp1 : p≤1) (hg : 0<γ) (hg1 : γ≤1)
    (cuts : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ))
    (edges : 24*(C.choose 2:ℝ)*Real.log (Fintype.card V:ℝ)/γ^2 ≤ p*(Fintype.card V:ℝ)^2)
    (degrees : 12*Real.log (Fintype.card V:ℝ) ≤ γ^2*p*
      (SteinerDegreeConcentration.replication (Fintype.card V) C:ℝ)) :
    eventMass s p (fun A => CutFails B p γ A ∨ EdgesFail B p γ A ∨ DegreesFail B C p γ A)
      ≤ Real.exp (-(Fintype.card V:ℝ)) + 3/(Fintype.card V:ℝ) := by
  have size : ∀ i ∈ s, (B i).card≤C := fun i hi => (uniform i hi).le
  have a : eventMass s p (CutFails B p γ) ≤ Real.exp (-(Fintype.card V:ℝ)) :=
    SteinerUpperUniform.failure_mass_le B s design (by omega) size hp hp1 hg hg1 cuts
  have b : eventMass s p (EdgesFail B p γ) ≤ 1/(Fintype.card V:ℝ) :=
    SteinerLemma54.badMass_le_inv B s design hn hC size hp hp1 hg hg1 edges
  have c : eventMass s p (DegreesFail B C p γ) ≤ 2/(Fintype.card V:ℝ) :=
    SteinerDegreeConcentration.failure_mass_le_inv B s design hC uniform (by omega) hp hp1 hg.le hg1 degrees
  have one := event_union s hp hp1 (CutFails B p γ) (fun A => EdgesFail B p γ A ∨ DegreesFail B C p γ A)
  have two := event_union s hp hp1 (EdgesFail B p γ) (DegreesFail B C p γ)
  calc
    _ ≤ _ := one
    _ ≤ _ := add_le_add a (two.trans (add_le_add b c))
    _ = _ := by ring

theorem choose_base (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2≤C) (hn : 2 ≤ Fintype.card V) (uniform : ∀ i ∈ s, (B i).card=C)
    {p q γ η : ℝ} (hp : 0<p) (hp1 : p≤1) (hq : 0≤q) (hq1 : q≤1)
    (hg : 0<γ) (hg1 : γ≤1) (hη : 0<η)
    (cuts : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ))
    (edges : 24*(C.choose 2:ℝ)*Real.log (Fintype.card V:ℝ)/γ^2 ≤ p*(Fintype.card V:ℝ)^2)
    (degrees : 12*Real.log (Fintype.card V:ℝ) ≤ γ^2*p*
      (SteinerDegreeConcentration.replication (Fintype.card V) C:ℝ))
    (active : ∀ i ∈ s, p=BlockThinning.activeProb (SteinerEdgePartition.blockEdges B i) q)
    (bad : Finset (Sym2 V) → Prop)
    (slack : Real.exp (-(Fintype.card V:ℝ)) + 3/(Fintype.card V:ℝ) +
      eventMass (⊤ : SimpleGraph V).edgeFinset q bad / η < 1) :
    ∃ A ⊆ s, ¬CutFails B p γ A ∧ ¬EdgesFail B p γ A ∧ ¬DegreesFail B C p γ A ∧
      SteinerConditioning.conditionalBad B s A q bad < η := by
  have h := base_error B s design hC hn uniform hp.le hp1 hg hg1 cuts edges degrees
  obtain ⟨A,hA,clean,thin⟩ := SteinerConditioning.fix_good_base B s design hp hp1 hq hq1 hη active
    (fun A => CutFails B p γ A ∨ EdgesFail B p γ A ∨ DegreesFail B C p γ A) bad
    ((add_le_add h le_rfl).trans_lt slack)
  exact ⟨A,hA,fun c => clean (Or.inl c),fun e => clean (Or.inr (Or.inl e)),
    fun d => clean (Or.inr (Or.inr d)),thin⟩

end SteinerBaseSelection
