import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Common domain of matchings into several vertex classes

If any sufficiently large subsets of two classes have a cross-edge, a
maximal matching covers at least half the smaller class. Repeat on the
surviving source vertices to obtain the indexed matchings in the red case of
Draganić–Petrova, Theorem 6.3, https://arxiv.org/html/2207.05048v2.
-/

open Finset
open scoped Classical

namespace SteinerCommonMatches
variable {V : Type*}

private def Fits (r : V → V → Prop) (U W : Finset V) (E : Finset (V × V)) : Prop :=
  (∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W ∧ r p.1 p.2) ∧
  Set.InjOn Prod.fst (E : Set (V × V)) ∧ Set.InjOn Prod.snd (E : Set (V × V))

theorem half (r : V → V → Prop) (U W : Finset V) (s : ℕ)
    (bigU : 2*s ≤ U.card) (bigW : U.card ≤ W.card)
    (joint : ∀ X ⊆ U, ∀ Y ⊆ W, s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, r x y) :
    ∃ S : Finset V, S ⊆ U ∧ U.card ≤ 2*S.card ∧
      ∃ f : ↥S ↪ V, ∀ x : ↥S, f x ∈ W ∧ r x.val (f x) := by
  let choices := (U ×ˢ W).powerset.filter (Fits r U W)
  have empty : ∅ ∈ choices := by simp [choices,Fits,Set.injOn_empty]
  obtain ⟨E,hE,maximal⟩ := Finset.exists_max_image choices Finset.card ⟨∅,empty⟩
  have fit : Fits r U W E := (Finset.mem_filter.mp hE).2
  let S := E.image Prod.fst
  let T := E.image Prod.snd
  have xs : S ⊆ U := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (fit.1 p hp).1
  have ys : T ⊆ W := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (fit.1 p hp).2.1
  have xcard : S.card=E.card := Finset.card_image_of_injOn fit.2.1
  have ycard : T.card=E.card := Finset.card_image_of_injOn fit.2.2
  have size : U.card ≤ 2*S.card := by
    by_contra! less
    have lx : s ≤ (U \ S).card := by rw [Finset.card_sdiff_of_subset xs]; omega
    have ly : s ≤ (W \ T).card := by rw [Finset.card_sdiff_of_subset ys]; omega
    obtain ⟨x,hx,y,hy,edge⟩ := joint (U\S) Finset.sdiff_subset (W\T) Finset.sdiff_subset lx ly
    obtain ⟨xu,xmiss⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨yw,ymiss⟩ := Finset.mem_sdiff.mp hy
    have fresh : (x,y)∉E := fun h => xmiss (Finset.mem_image_of_mem Prod.fst h)
    have extend : insert (x,y) E ∈ choices := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_product.mpr ⟨xu,yw⟩)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)),?_⟩
      refine ⟨?_,?_,?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨xu,yw,edge⟩
        · exact fit.1 p hp
      · rw [Finset.coe_insert,Set.injOn_insert fresh]
        exact ⟨fit.2.1,fun ⟨p,hp,eq⟩ => xmiss (Finset.mem_image.mpr ⟨p,hp,eq⟩)⟩
      · rw [Finset.coe_insert,Set.injOn_insert fresh]
        exact ⟨fit.2.2,fun ⟨p,hp,eq⟩ => ymiss (Finset.mem_image.mpr ⟨p,hp,eq⟩)⟩
    have contradiction := maximal (insert (x,y) E) extend
    rw [Finset.card_insert_of_notMem fresh] at contradiction
    omega
  have existsMate (x : ↥S) : ∃ y, (x.val,y) ∈ E := by
    obtain ⟨⟨a,b⟩,hp,eq⟩ := Finset.mem_image.mp x.property
    exact ⟨b,eq ▸ hp⟩
  choose mate owns using existsMate
  have injective : Function.Injective mate := by
    intro a b eq
    exact Subtype.ext (congrArg Prod.fst (fit.2.2 (owns a) (owns b) eq))
  exact ⟨S,xs,size,⟨mate,injective⟩,fun x => (fit.1 _ (owns x)).2⟩

/-- All matching maps can be restricted to one common subset of the base class. -/
theorem simultaneous (r : V → V → Prop) (U : Finset V) (s : ℕ)
    {k : ℕ} (W : Fin k → Finset V) (big : 2^k*s ≤ U.card)
    (parts : ∀ i, U.card ≤ (W i).card)
    (joint : ∀ i, ∀ X ⊆ U, ∀ Y ⊆ W i, s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, r x y) :
    ∃ S : Finset V, S ⊆ U ∧ U.card ≤ 2^k*S.card ∧
      ∀ i, ∃ f : ↥S ↪ V, ∀ x : ↥S, f x ∈ W i ∧ r x.val (f x) := by
  induction k generalizing U with
  | zero =>
    exact ⟨U,Finset.Subset.rfl,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have arithmetic : 2^(k+1)*s = 2*(2^k*s) := by rw [pow_succ]; ring
    obtain ⟨M,sub,halfSize,first,firstOk⟩ := half r U (W 0) s
      (by
        have pow : 0 < (2:ℕ)^k := by positivity
        have low := Nat.mul_le_mul_right s pow
        omega) (parts 0) (joint 0)
    have bigM : 2^k*s ≤ M.card := by omega
    obtain ⟨S,sm,bound,rest⟩ := ih M (fun j => W j.succ) bigM
      (fun j => (Finset.card_le_card sub).trans (parts j.succ))
      (fun j X XM Y YW => joint j.succ X (XM.trans sub) Y YW)
    let incl : ↥S ↪ ↥M := ⟨fun x => ⟨x.val,sm x.property⟩,fun x y h => Subtype.ext (congrArg (fun z : ↥M => z.val) h)⟩
    refine ⟨S,sm.trans sub,?_ ,?_⟩
    · have h := Nat.mul_le_mul_left 2 bound
      rw [pow_succ]
      nlinarith only [halfSize,h]
    · refine Fin.cases ?_ (fun j => rest j)
      exact ⟨incl.trans first,fun x => firstOk (incl x)⟩

end SteinerCommonMatches
