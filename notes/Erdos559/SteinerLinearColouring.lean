import notes.Erdos559.SteinerMatchingExtraction
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Colouring sampled blocks of a Steiner pair design

The hypergraph-colouring input to the matching argument in Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*, Theorem 3.15 and
Lemma 5.13 (https://arxiv.org/abs/2207.05048), appears as an independently
formalized bounded-rank colouring statement in the Erdős 19 reduction
`Erdos19.erdos_19.variants.large_n.R1.H1.R1.H1.R1`. Its hypothesis `H1`
is reproduced in `LinearFamilyColouring` to give this module an explicit,
reusable interface.

For any positive slack, a sufficiently large reference degree `t` permits at
most `(1+γ)t` colours when every sampled block degree is at most
`(1+min(γ/4,1))t`. Each colour class is a matching of blocks. Under the
near-regular lower bound, `near_perfect` applies the matching extraction
theorem with `γ=η³`.
-/

open Finset SteinerCut SteinerDegreeConcentration SteinerMatchingExtraction
open scoped BigOperators

universe u

namespace SteinerLinearColouring

/-- The exact proposition `H1` in the indicated Erdős 19 reduction. -/
def LinearFamilyColouring : Prop :=
  ∀ R q : ℕ, 2 ≤ q → ∃ D₀ : ℕ, ∀ n D : ℕ, D₀ ≤ D → ∀ H : Finset (Finset (Fin n)),
    (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ R) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ x : Fin n, (H.filter (fun A => x ∈ A)).card ≤ D) →
    ∃ c : Finset (Fin n) → Fin (D + D / q),
      ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

open scoped Classical

noncomputable def tolerance (γ : ℝ) : ℝ := min (γ/4) 1

theorem choose_precision {γ : ℝ} (hγ : 0 < γ) : ∃ q : ℕ, 2 ≤ q ∧ 4 ≤ γ*(q:ℝ) := by
  obtain ⟨q, big⟩ := exists_nat_ge (max (2:ℝ) (4/γ))
  have hq : (2:ℝ) ≤ q := (le_max_left ..).trans big
  have div : (4:ℝ)/γ ≤ q := (le_max_right ..).trans big
  exact ⟨q, by exact_mod_cast hq, by simpa only [mul_comm] using (div_le_iff₀ hγ).mp div⟩

theorem palette_bound {t γ : ℝ} (ht : 0 ≤ t) {q D : ℕ} (hq : 2 ≤ q)
    (precision : 4 ≤ γ*(q:ℝ)) (degree : (D:ℝ) ≤ (1+tolerance γ)*t) :
    ((D+D/q:ℕ):ℝ) ≤ (1+γ)*t := by
  have tq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have slack : 1+tolerance γ ≤ γ*(q:ℝ)/2 := by
    have hh : tolerance γ ≤ 1 := min_le_right ..
    linarith
  have trunc : ((D/q:ℕ):ℝ) * (q:ℝ) ≤ D := by exact_mod_cast Nat.div_mul_le_self D q
  have allowed : ((D/q:ℕ):ℝ) * (q:ℝ) ≤ (γ*t/2)*(q:ℝ) := calc
    _ ≤ (D:ℝ) := trunc
    _ ≤ _ := degree
    _ ≤ (γ*(q:ℝ)/2)*t := mul_le_mul_of_nonneg_right slack ht
    _ = _ := by ring
  have extra := le_of_mul_le_mul_right allowed tq
  have tol : tolerance γ ≤ γ/4 := min_le_left ..
  push_cast
  nlinarith only [degree, extra, mul_le_mul_of_nonneg_right tol ht, Nat.cast_nonneg (α := ℝ) (D/q)]

theorem index_unique {I : Type*} {n C : ℕ} (B : I → Finset (Fin n)) (blocks : Finset I)
    (design : PairDesign B blocks) (hC : 2 ≤ C) (uniform : ∀ i ∈ blocks, (B i).card = C)
    {i j : I} (hi : i ∈ blocks) (hj : j ∈ blocks) (same : B i = B j) : i = j := by
  have large : 1 < (B i).card := by rw [uniform i hi]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
  exact (design x y ne).unique ⟨hi,hx,hy⟩ ⟨hj, same ▸ hx, same ▸ hy⟩

/-- Lifting the colour function from the actual vertex subsets back to block labels. -/
theorem apply_colouring {I : Type*} {n C q D : ℕ} (B : I → Finset (Fin n)) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (hC : 2 ≤ C)
    (uniform : ∀ i ∈ blocks, (B i).card = C) (degree : ∀ x : Fin n, (through B A x).card ≤ D)
    (input : ∀ H : Finset (Finset (Fin n)),
      (∀ S ∈ H, 2 ≤ S.card ∧ S.card ≤ C) →
      (∀ S ∈ H, ∀ T ∈ H, S ≠ T → (S ∩ T).card ≤ 1) →
      (∀ x : Fin n, (H.filter (fun S => x ∈ S)).card ≤ D) →
      ∃ c : Finset (Fin n) → Fin (D+D/q),
        ∀ S ∈ H, ∀ T ∈ H, S ≠ T → (S ∩ T).Nonempty → c S ≠ c T) :
    ∃ c : I → Fin (D+D/q),
      ∀ j, ((classBlocks A c j : Finset I) : Set I).PairwiseDisjoint B := by
  classical
  let H := A.image B
  have rank : ∀ S ∈ H, 2 ≤ S.card ∧ S.card ≤ C := by
    intro S hS
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    simp [uniform i (sub hi), hC]
  have linear : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → (S ∩ T).card ≤ 1 := by
    intro S hS T hT different
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨hxi,hxj⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyi,hyj⟩ := Finset.mem_inter.mp hy
    exact different (congrArg B ((design x y ne).unique ⟨sub hi,hxi,hyi⟩ ⟨sub hj,hxj,hyj⟩))
  have bound (x : Fin n) : (H.filter (fun S => x ∈ S)).card ≤ D := by
    have incl : H.filter (fun S => x ∈ S) ⊆ (through B A x).image B := by
      intro S hS
      obtain ⟨hS,hx⟩ := Finset.mem_filter.mp hS
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_image.mpr ⟨i, by simpa only [through, Finset.mem_filter] using And.intro hi hx, rfl⟩
    exact ((Finset.card_le_card incl).trans Finset.card_image_le).trans (degree x)
  obtain ⟨c,ok⟩ := input H rank linear bound
  refine ⟨fun i => c (B i), ?_⟩
  intro j i hi k hk different
  simp only [Finset.mem_coe, classBlocks, Finset.mem_filter] at hi hk
  obtain ⟨hiA,ci⟩ := hi
  obtain ⟨hkA,ck⟩ := hk
  apply Finset.disjoint_left.mpr
  intro x hxi hxk
  have distinct : B i ≠ B k := fun eq => different (index_unique B blocks design hC uniform (sub hiA) (sub hkA) eq)
  have no := ok _ (Finset.mem_image_of_mem _ hiA) _ (Finset.mem_image_of_mem _ hkA)
    distinct ⟨x,Finset.mem_inter.mpr ⟨hxi,hxk⟩⟩
  exact no (ci.trans ck.symm)

/-- The threshold `N` depends on rank and precision, uniformly in the design and its vertex count. -/
theorem proper_for_large_t (input : LinearFamilyColouring) (C : ℕ) (hC : 2 ≤ C)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ (I : Type u) (n : ℕ) (B : I → Finset (Fin n)) (blocks A : Finset I),
      PairDesign B blocks → A ⊆ blocks → (∀ i ∈ blocks, (B i).card = C) →
      ∀ t : ℝ, (N:ℝ) ≤ t →
      (∀ v, ((through B A v).card:ℝ) ≤ (1+tolerance γ)*t) →
      ∃ (z : ℕ) (colour : I → Fin z), (z:ℝ) ≤ (1+γ)*t ∧
        ∀ j, ((classBlocks A colour j : Finset I) : Set I).PairwiseDisjoint B := by
  obtain ⟨q,hq,prec⟩ := choose_precision hγ
  obtain ⟨N,works⟩ := input C q hq
  refine ⟨N, ?_⟩
  intro I n B blocks A design sub uniform t big degrees
  have ht : 0 ≤ t := (Nat.cast_nonneg N).trans big
  let D := ⌊(1+tolerance γ)*t⌋₊
  have tolpos : 0 ≤ tolerance γ := le_min (by linarith) (by norm_num)
  have value : 0 ≤ (1+tolerance γ)*t := mul_nonneg (by linarith) ht
  have enough : N ≤ D := Nat.le_floor (big.trans (by nlinarith only [mul_nonneg tolpos ht]))
  have cutoff (v : Fin n) : (through B A v).card ≤ D := Nat.le_floor (degrees v)
  obtain ⟨colour,classes⟩ := apply_colouring B blocks A design sub hC uniform cutoff (works n D enough)
  exact ⟨D+D/q,colour,palette_bound ht hq prec (Nat.floor_le value),classes⟩

/-- Applying the colouring and extraction yields the actual almost-spanning block matchings. -/
theorem near_perfect (input : LinearFamilyColouring) (C : ℕ) (hC : 2 ≤ C)
    {η : ℝ} (hη : 0 < η) (small : η ≤ 1/2) :
    ∃ N : ℕ, ∀ (I : Type u) (n : ℕ), 0 < n → ∀ (B : I → Finset (Fin n)) (blocks A : Finset I),
      PairDesign B blocks → A ⊆ blocks → (∀ i ∈ blocks, (B i).card = C) →
      ∀ t : ℝ, (N:ℝ) ≤ t →
      (∀ v, (1-tolerance (η^3))*t ≤ ((through B A v).card:ℝ)) →
      (∀ v, ((through B A v).card:ℝ) ≤ (1+tolerance (η^3))*t) →
      ∃ (z : ℕ) (colour : I → Fin z) (good : Finset (Fin z)),
        (∀ j, ((classBlocks A colour j : Finset I) : Set I).PairwiseDisjoint B) ∧
        (1-η)*t ≤ good.card ∧ (good.card:ℝ) ≤ (1+η)*t ∧
        ∀ j ∈ good, (1-η)*(n:ℝ) ≤ (covered B A colour j).card := by
  have cube : 0 < η^3 := pow_pos hη _
  obtain ⟨N,colours⟩ := proper_for_large_t.{u} input C hC cube
  refine ⟨N, ?_⟩
  intro I n hn B blocks A design sub uniform t big low high
  let : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  obtain ⟨z,colour,palette,classes⟩ := colours I n B blocks A design sub uniform t big high
  have ht : 0 ≤ t := (Nat.cast_nonneg N).trans big
  have gamma : 2*η^3 ≤ η^2 := by nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg η)]
  have tol : tolerance (η^3) ≤ η^3 := (min_le_left ..).trans (by linarith only [cube])
  have lower (v : Fin n) : (1-η^3)*t ≤ ((through B A v).card:ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left tol 1) ht).trans (low v)
  let labels : Finset (Fin z) := Finset.univ
  have result := extract B A colour labels (fun _ _ => Finset.mem_univ _)
    (fun j _ => classes j) ht cube.le hη small gamma lower (by simpa [labels] using palette)
  refine ⟨z,colour,spanningClasses B A colour labels η,classes,result.1,result.2.1,?_⟩
  intro j hj
  simpa only [Fintype.card_fin] using result.2.2 j hj

end SteinerLinearColouring
