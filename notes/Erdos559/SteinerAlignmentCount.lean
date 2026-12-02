import notes.Erdos559.SteinerTransversalCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Counting ways to align a set of partition cells

For Claim 6 in Lemma 5.22 of Draganić–Petrova, a support of r cells can
be incident with at most b^r different r-subsets of classes when each
cell is frequent in at most b classes. Together with the transversal
lower bound and the bound on bad supports this gives a finite lower
bound on the number of admissible supports in one layer.
-/

open Finset
open scoped Classical BigOperators

namespace SteinerAlignmentCount
variable {J V I : Type*}

def Aligned (allowed : J → Finset V) (E : Finset J) (S : Finset V) : Prop :=
  ∃ e : ↥E ≃ ↥S, ∀ j, (e j).val ∈ allowed j.val

theorem upper (allowed : J → Finset V) (Q : Finset J) (r b : ℕ) (S : Finset V)
    (sz : S.card=r)
    (hits : ∀ x∈S, (Q.filter fun j => x∈allowed j).card≤b) :
    ((Q.powersetCard r).bipartiteBelow (Aligned allowed) S).card ≤ b^r := by
  let choices (x : V) := Q.filter fun j => x∈allowed j
  let family := (Q.powersetCard r).bipartiteBelow (Aligned allowed) S
  have choosing (E : ↥family) : ∃ f : ↥E.val ≃ ↥S, ∀ j, (f j).val ∈ allowed j.val :=
    (Finset.mem_bipartiteBelow (Aligned allowed)).mp E.property |>.2
  choose f covers using choosing
  let g (E : ↥family) (x : ↥S) : ↥(choices x.val) :=
    ⟨((f E).symm x).val,by
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_powersetCard.mp ((Finset.mem_bipartiteBelow
        (Aligned allowed)).mp E.property).1).1 ((f E).symm x).property,?_⟩
      simpa only [Equiv.apply_symm_apply] using covers E ((f E).symm x)⟩
  have inject : Function.Injective g := by
    have inclusion (E E' : ↥family) (eq : g E=g E') : E.val ⊆ E'.val := by
      intro j hj
      let x : ↥S := (f E) ⟨j,hj⟩
      have same := congrArg (fun z : ↥(choices x.val) => z.val) (congrFun eq x)
      change ((f E).symm x).val = ((f E').symm x).val at same
      have inside := ((f E').symm x).property
      rw [←same] at inside
      simpa [x] using inside
    intro E E' eq
    exact Subtype.ext (Finset.Subset.antisymm (inclusion E E' eq) (inclusion E' E eq.symm))
  calc
    _ = Fintype.card ↥family := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (∀ x : ↥S, ↥(choices x.val)) := Fintype.card_le_of_injective g inject
    _ = ∏ x : ↥S, (choices x.val).card := by simp only [Fintype.card_pi,Fintype.card_coe]
    _ ≤ ∏ _x : ↥S, b := Finset.prod_le_prod' fun x _ => hits x.val x.property
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_coe,sz]

theorem lower (allowed : J → Finset V) (T : Finset V) (good : Finset (Finset V))
    {E : Finset J} {r d : ℕ} (size : E.card=r)
    (sub : ∀ j∈E, allowed j ⊆ T) (frequent : ∀ j∈E, d≤(allowed j).card) :
    d.choose r - ((T.powersetCard r)\good).card ≤
      (good.bipartiteAbove (Aligned allowed) E).card := by
  let e : ↥E ≃ Fin r := Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans size)
  let A (i : Fin r) := allowed (e.symm i).val
  let supports := SteinerTransversalCount.supports T A
  let bad := T.powersetCard r \ good
  have many : d.choose r ≤ supports.card := SteinerTransversalCount.choose_le_transversal_card T A
    (fun i => sub _ (e.symm i).property) (fun i => frequent _ (e.symm i).property)
  have covers : supports \ bad ⊆ good.bipartiteAbove (Aligned allowed) E := by
    intro S h
    obtain ⟨valid,keep⟩ := Finset.mem_sdiff.mp h
    obtain ⟨inT,sz,p,works⟩ := SteinerTransversalCount.mem_supports.mp valid
    apply (Finset.mem_bipartiteAbove (Aligned allowed)).mpr
    refine ⟨?_,⟨e.trans p,?_⟩⟩
    · by_contra miss
      exact keep (Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨inT,sz⟩,miss⟩)
    · intro j
      change (p (e j)).val ∈ allowed j.val
      simpa only [A,Equiv.symm_apply_apply] using works (e j)
  have split : supports.card ≤ (supports \ bad).card+bad.card :=
    Finset.card_le_card_sdiff_add_card
  have lowerBound := Finset.card_le_card covers
  dsimp only [bad] at split lowerBound
  omega

noncomputable def nice (allowed : J → Finset V) (Q : Finset J) (r : ℕ)
    (good : Finset (Finset V)) : Finset (Finset V) :=
  good.filter fun S => ∃ E∈Q.powersetCard r, Aligned allowed E S

theorem nice_count (allowed : J → Finset V) (T : Finset V) (good : Finset (Finset V))
    (Q : Finset J) (r d b : ℕ)
    (valid : good ⊆ T.powersetCard r)
    (sub : ∀ j∈Q, allowed j ⊆ T) (frequent : ∀ j∈Q, d≤(allowed j).card)
    (hits : ∀ x∈T,(Q.filter fun j => x∈allowed j).card≤b) :
    Q.card.choose r*(d.choose r - (T.powersetCard r \ good).card) ≤
      (nice allowed Q r good).card*b^r := by
  let classes := Q.powersetCard r
  let good' := nice allowed Q r good
  have row (E : Finset J) (he : E∈classes) :
      d.choose r - (T.powersetCard r \ good).card ≤
        (good'.bipartiteAbove (Aligned allowed) E).card := by
    obtain ⟨eqQ,sizeE⟩ := Finset.mem_powersetCard.mp he
    have exactRow : good.bipartiteAbove (Aligned allowed) E =
        good'.bipartiteAbove (Aligned allowed) E := by
      ext S
      rw [Finset.mem_bipartiteAbove,Finset.mem_bipartiteAbove]
      exact ⟨fun h => ⟨Finset.mem_filter.mpr ⟨h.1,E,he,h.2⟩,h.2⟩,
        fun h => ⟨(Finset.mem_filter.mp h.1).1,h.2⟩⟩
    rw [←exactRow]
    exact lower allowed T good sizeE (fun j hj => sub j (eqQ hj))
      (fun j hj => frequent j (eqQ hj))
  have col (S : Finset V) (hS : S∈good') :
      (classes.bipartiteBelow (Aligned allowed) S).card ≤ b^r := by
    obtain ⟨inT,sz⟩ := Finset.mem_powersetCard.mp (valid (Finset.mem_filter.mp hS).1)
    exact upper allowed Q r b S sz (fun x hx => hits x (inT hx))
  simpa only [classes,Finset.card_powersetCard] using
    Finset.card_mul_le_card_mul (Aligned allowed) row col

/-- Average the admissible supports over the layers. This gives the
finite form of Claim 6 before specialising the binomial bounds. -/
theorem common (L : Finset I) (T : Finset V) (good : Finset (Finset V))
    (Q : I → Finset J) (allowed : I → J → Finset V)
    (r q d b : ℕ) (nonempty : good.Nonempty) (valid : good ⊆ T.powersetCard r)
    (classes : ∀ i∈L, q≤(Q i).card)
    (sub : ∀ i∈L, ∀ j∈Q i, allowed i j ⊆ T)
    (frequent : ∀ i∈L, ∀ j∈Q i, d≤(allowed i j).card)
    (hits : ∀ i∈L, ∀ x∈T, ((Q i).filter fun j => x∈allowed i j).card≤b) :
    ∃ S∈good, L.card*(q.choose r*(d.choose r - (T.powersetCard r \ good).card)) ≤
      T.card.choose r*b^r*(L.filter fun i => S∈nice (allowed i) (Q i) r good).card := by
  let rel (i : I) (S : Finset V) := S∈nice (allowed i) (Q i) r good
  let f (S : Finset V) := (L.bipartiteBelow rel S).card
  let C := (d.choose r - (T.powersetCard r \ good).card)
  obtain ⟨S,hs,big⟩ := Finset.exists_max_image good f nonempty
  have row (i : I) (hi : i∈L) :
      q.choose r*C ≤ (good.bipartiteAbove rel i).card*b^r := by
    have rowCount := nice_count (allowed i) T good (Q i) r d b valid
      (sub i hi) (frequent i hi) (hits i hi)
    have above : good.bipartiteAbove rel i = nice (allowed i) (Q i) r good := by
      ext A
      rw [Finset.mem_bipartiteAbove]
      exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    rw [above]
    exact (Nat.mul_le_mul_right C (Nat.choose_le_choose r (classes i hi))).trans rowCount
  refine ⟨S,hs,?_⟩
  calc
    _ = ∑ _i∈L,q.choose r*C := by simp [C]
    _ ≤ ∑ i∈L,(good.bipartiteAbove rel i).card*b^r := Finset.sum_le_sum row
    _ = (∑ A∈good,f A)*b^r := by rw [← Finset.sum_mul,Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel]
    _ ≤ (∑ _A∈good,f S)*b^r := Nat.mul_le_mul_right _ (Finset.sum_le_sum big)
    _ = good.card*b^r*f S := by simp only [Finset.sum_const_nat]; ring
    _ ≤ _ := by
      change good.card*b^r*f S ≤ T.card.choose r*b^r*f S
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      simpa only [Finset.card_powersetCard] using Finset.card_le_card valid

end SteinerAlignmentCount
