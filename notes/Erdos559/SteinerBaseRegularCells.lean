import notes.Erdos559.SteinerHostColourAssembly
import notes.Erdos559.SteinerRegularCollection
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-!
# Monochromatic regular cells in the base host

The colour complementary to the regular red graph is also regular
where all sufficiently large host cuts have density near the sampling
rate. A finite Ramsey argument then yields the 21 cells of one colour.
-/

open Finset SimpleGraph
open SteinerHostColourAssembly
open scoped Classical

namespace SteinerBaseRegularCells

variable {V : Type*}

/-- On each cut the blue and red edge counts partition the host count. -/
theorem density_sdiff (H R : SimpleGraph V) (sub : R ≤ H) (X Y : Finset V) :
    SparsePairs.density (H \ R) X Y =
      SparsePairs.density H X Y - SparsePairs.density R X Y := by
  have edges : (H \ R).interedges X Y = H.interedges X Y \ R.interedges X Y := by
    ext xy
    obtain ⟨x,y⟩ := xy
    rw [Finset.mem_sdiff,H.mk_mem_interedges_iff,R.mk_mem_interedges_iff,
      (H \ R).mk_mem_interedges_iff]
    change (x ∈ X ∧ y ∈ Y ∧ (H.Adj x y ∧ ¬R.Adj x y)) ↔
      (x ∈ X ∧ y ∈ Y ∧ H.Adj x y) ∧ ¬(x ∈ X ∧ y ∈ Y ∧ R.Adj x y)
    tauto
  have includeEdges : R.interedges X Y ⊆ H.interedges X Y := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,e⟩ := R.mk_mem_interedges_iff.mp h
    exact H.mk_mem_interedges_iff.mpr ⟨hx,hy,sub e⟩
  rw [SteinerSubcutTransfer.density_inst _ _ X Y,
    SteinerSubcutTransfer.density_inst H _ X Y,
    SteinerSubcutTransfer.density_inst R _ X Y, edges,Finset.card_sdiff_of_subset includeEdges,
    Nat.cast_sub (Finset.card_le_card includeEdges),sub_div]

/-- Convert the count interval on a nonempty cut to the density window. -/
theorem window_of_counts (H : SimpleGraph V) (X Y : Finset V) {p γ : ℝ}
    (xpos : X.Nonempty) (ypos : Y.Nonempty)
    (lo : (1-γ)*p*((X.card:ℝ)*Y.card) ≤ ((H.interedges X Y).card:ℝ))
    (hi : ((H.interedges X Y).card:ℝ) ≤ (1+γ)*p*((X.card:ℝ)*Y.card)) :
    |SparsePairs.density H X Y-p| ≤ γ*p := by
  have denpos : 0 < (X.card:ℝ)*Y.card := mul_pos
    (by exact_mod_cast xpos.card_pos) (by exact_mod_cast ypos.card_pos)
  rw [SteinerSubcutTransfer.density_inst H _ X Y]
  have low := (le_div_iff₀ denpos).mpr lo
  have high := (div_le_iff₀ denpos).mpr hi
  refine abs_le.mpr ⟨le_sub_iff_add_le.mpr ?_,sub_le_iff_le_add.mpr ?_⟩
  · exact (show -(γ*p)+p = (1-γ)*p by ring).le.trans low
  · exact high.trans_eq (by ring)

/-- This is the density window supplied by absence of the two-sided
failure event in the base Steiner block sample. -/
theorem block_window {I : Type*} [Fintype V] [Nonempty V]
    (B : I → Finset V) (A : Finset I) {p γ : ℝ} (γ0 : 0 < γ)
    (good : ¬ ∃ X Y : Finset V, Disjoint X Y ∧
      γ*(Fintype.card V:ℝ) ≤ X.card ∧ γ*(Fintype.card V:ℝ) ≤ Y.card ∧
      (SteinerUpperUniform.LowerBadCut B p γ X Y A ∨ SteinerUpperUniform.BadCut B p γ X Y A))
    (X Y : Finset V) (apart : Disjoint X Y)
    (xroom : γ*(Fintype.card V:ℝ) ≤ X.card) (yroom : γ*(Fintype.card V:ℝ) ≤ Y.card) :
    |SparsePairs.density (SteinerCut.blockGraph B A) X Y-p| ≤ γ*p := by
  have n0 : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have x0 : X.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (mul_pos γ0 n0).trans_le xroom)
  have y0 : Y.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (mul_pos γ0 n0).trans_le yroom)
  apply window_of_counts _ X Y x0 y0
  · exact le_of_not_gt (fun lo => good ⟨X,Y,apart,xroom,yroom,Or.inl lo⟩)
  · exact le_of_not_gt (fun hi => good ⟨X,Y,apart,xroom,yroom,Or.inr hi⟩)

/-- Red regularity and a two-sided host window give regularity in both
colours. At least one of the two colours is dense in the base cut. -/
theorem pair_colours (H R : SimpleGraph V) (sub : R ≤ H) (X Y : Finset V)
    {ε γ p : ℝ} (p0 : 0 ≤ p) (hε : ε ≤ 1) (γ0 : 0 ≤ γ) (γhalf : γ ≤ 1/2)
    (red : SparsePairs.Regular R ε p X Y)
    (window : ∀ U ⊆ X, ∀ W ⊆ Y, ε*(X.card:ℝ) ≤ U.card → ε*(Y.card:ℝ) ≤ W.card →
      |SparsePairs.density H U W-p| ≤ γ*p) :
    SparsePairs.Regular R (ε+2*γ) p X Y ∧
      SparsePairs.Regular (H \ R) (ε+2*γ) p X Y ∧
      (p/4 ≤ SparsePairs.density R X Y ∨ p/4 ≤ SparsePairs.density (H \ R) X Y) := by
  have base := window X (Subset.refl _) Y (Subset.refl _)
    (mul_le_of_le_one_left (by positivity) hε) (mul_le_of_le_one_left (by positivity) hε)
  have raised : ε ≤ ε+2*γ := by linarith
  have room (A B : Finset V) (h : (ε+2*γ)*(A.card:ℝ) ≤ B.card) : ε*(A.card:ℝ) ≤ B.card :=
    (mul_le_mul_of_nonneg_right raised (by positivity)).trans h
  refine ⟨⟨red.1,?_⟩,⟨red.1,?_⟩,?_⟩
  · intro U uX W wY uSize wSize
    exact (red.2 U uX W wY (room X U uSize) (room Y W wSize)).trans
      (mul_le_mul_of_nonneg_right raised p0)
  · intro U uX W wY uSize wSize
    have r := red.2 U uX W wY (room X U uSize) (room Y W wSize)
    have h := window U uX W wY (room X U uSize) (room Y W wSize)
    have hostChange : |SparsePairs.density H U W-SparsePairs.density H X Y| ≤ 2*γ*p := by
      have triangle := abs_sub_le (SparsePairs.density H U W) p (SparsePairs.density H X Y)
      rw [abs_sub_comm p (SparsePairs.density H X Y)] at triangle
      linarith only [triangle,h,base]
    rw [density_sdiff H R sub U W,density_sdiff H R sub X Y]
    rw [show (SparsePairs.density H U W - SparsePairs.density R U W) -
        (SparsePairs.density H X Y - SparsePairs.density R X Y) =
        (SparsePairs.density H U W - SparsePairs.density H X Y) -
        (SparsePairs.density R U W - SparsePairs.density R X Y) by ring]
    have triangle := abs_sub_le (SparsePairs.density H U W-SparsePairs.density H X Y)
      (0:ℝ) (SparsePairs.density R U W-SparsePairs.density R X Y)
    rw [sub_zero,zero_sub,abs_neg] at triangle
    linarith only [triangle,hostChange,r]
  · have half : p/2 ≤ SparsePairs.density H X Y := by
      linarith only [(abs_le.mp base).1,mul_le_mul_of_nonneg_right γhalf p0]
    by_cases heavy : p/4 ≤ SparsePairs.density R X Y
    · exact Or.inl heavy
    · right
      rw [density_sdiff H R sub X Y]
      linarith only [half,lt_of_not_ge heavy]

private theorem pair_test {ι : Type*} [DecidableEq ι] (R : SimpleGraph V) (C : ι → Finset V)
    (i j : ι) (d : ℝ) (ne : i ≠ j) :
    (∀ x ∈ ({i,j}:Finset ι), ∀ y ∈ ({i,j}:Finset ι), x ≠ y →
      d ≤ SparsePairs.density R (C x) (C y)) ↔ d ≤ SparsePairs.density R (C i) (C j) := by
  constructor
  · intro h
    exact h i (by simp) j (by simp) ne
  · intro h x hx y hy different
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (different rfl).elim
    · exact h
    · rwa [SteinerCycleArms.density_swap]
    · exact (different rfl).elim

/-- A bound on the fraction of bad pairs supplies the strict
counting hypothesis for choosing an entirely regular subcollection. -/
theorem choose_room (n r bad : ℕ) (r2 : 2 ≤ r) (rn : r ≤ n)
    (few : bad*r.choose 2 < n.choose 2) :
    bad*(n-2).choose (r-2) < n.choose r := by
  have pos : 0 < (n-2).choose (r-2) := Nat.choose_pos (Nat.sub_le_sub_right rn _)
  have strict : (bad*(n-2).choose (r-2))*r.choose 2 < n.choose r*r.choose 2 := calc
    _ = (bad*r.choose 2)*((n-2).choose (r-2)) := by ac_rfl
    _ < n.choose 2*((n-2).choose (r-2)) := Nat.mul_lt_mul_of_pos_right few pos
    _ = _ := (Nat.choose_mul r2).symm
  exact Nat.lt_of_mul_lt_mul_right strict

/-- The team's ordered bad-pair bound implies the required counting
margin once the regularity tolerance is small compared to the Ramsey order. -/
theorem choose_room_of_team (n r bad : ℕ) {ε : ℝ} (r2 : 2 ≤ r) (rn : r ≤ n)
    (few : (bad:ℝ) ≤ (ε/2)*n*((n:ℝ)-1)/2) (small : ε*(r.choose 2:ℝ) < 2) :
    bad*(n-2).choose (r-2) < n.choose r := by
  apply choose_room n r bad r2 rn
  have n2 : 2 ≤ n := r2.trans rn
  have n1 : 1 ≤ n := by omega
  have raw : n.choose 2*2 = n*(n-1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1
  have cast : (n.choose 2:ℝ)*2 = (n:ℝ)*((n:ℝ)-1) := by
    have castRaw := congrArg (fun a : ℕ => (a:ℝ)) raw
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub n1,Nat.cast_one] using castRaw
  have scale : 0 < (n:ℝ)*((n:ℝ)-1) := by
    have order : (2:ℝ) ≤ n := by exact_mod_cast n2
    exact mul_pos (by linarith only [order]) (by linarith only [order])
  have bounds : (bad:ℝ)*(r.choose 2:ℝ) < (n.choose 2:ℝ) := calc
    _ ≤ ((ε/2)*n*((n:ℝ)-1)/2)*(r.choose 2:ℝ) :=
      mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _)
    _ = (ε*(r.choose 2:ℝ)/4)*((n:ℝ)*((n:ℝ)-1)) := by ring
    _ < (1/2:ℝ)*((n:ℝ)*((n:ℝ)-1)) :=
      mul_lt_mul_of_pos_right (by linarith only [small]) scale
    _ = _ := by linarith only [cast]
  exact_mod_cast bounds

set_option maxHeartbeats 850000 in
/-- Find 21 equal regular cells in one colour of the base host using
the ordered-partition adapter's unordered exceptional-pair list. -/
theorem dense_cells [Fintype V] {t : ℕ} (H R : SimpleGraph V) (sub : R ≤ H)
    (C : Fin t → Finset V) (T : Finset (Fin t)) (bad : Finset (Finset (Fin t))) (b r : ℕ)
    {ε γ p : ℝ} (p0 : 0 ≤ p) (hε : ε ≤ 1) (γ0 : 0 ≤ γ) (γhalf : γ ≤ 1/2)
    (b0 : 0 < b) (size : ∀ i, (C i).card = b)
    (apart : Pairwise fun i j => Disjoint (C i) (C j))
    (pairs : bad ⊆ T.powersetCard 2)
    (room : bad.card*(T.card-2).choose (r-2) < T.card.choose r)
    (ramsey : (21+21).choose 21 ≤ r)
    (reg : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ({i,j}:Finset (Fin t)) ∉ bad →
      SparsePairs.Regular R ε p (C i) (C j))
    (witnessScale : γ*(Fintype.card V:ℝ) ≤ ε*b)
    (ambient : ∀ X Y : Finset V, Disjoint X Y →
      γ*(Fintype.card V:ℝ) ≤ X.card → γ*(Fintype.card V:ℝ) ≤ Y.card →
      |SparsePairs.density H X Y-p| ≤ γ*p) :
    ∃ colour, ∃ U ⊆ T.image C, U.card = 21 ∧
      (∀ X ∈ U, X.card = b) ∧
      ∀ X ∈ U, ∀ Y ∈ U, X ≠ Y →
        SparsePairs.Regular (colourHost H R colour) (ε+2*γ) p X Y ∧
          p/4 ≤ SparsePairs.density (colourHost H R colour) X Y := by
  have chooseCap : 2 ≤ (21+21).choose 21 :=
    (show 2 ≤ 21+1 by omega).trans
      ((Nat.choose_succ_self_right 21).symm.le.trans (Nat.choose_le_choose 21 (by omega)))
  have r2 : 2 ≤ r := chooseCap.trans ramsey
  obtain ⟨S,member,clear,_⟩ := RegularCollection.regular_nice_collection T bad
    ({()} : Finset Unit) (fun _ => T) r2 pairs (by simp)
    (fun _ _ => Subset.refl _) (fun _ _ => le_rfl) room
  obtain ⟨incl,number⟩ := Finset.mem_powersetCard.mp member
  have inj : Function.Injective C := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((size i).symm ▸ b0)
    exact Finset.disjoint_left.mp (apart ne) hx (eq ▸ hx)
  have usable (i : Fin t) (iS : i ∈ S) (j : Fin t) (jS : j ∈ S) (ne : i ≠ j) :
      SparsePairs.Regular R (ε+2*γ) p (C i) (C j) ∧
        SparsePairs.Regular (H \ R) (ε+2*γ) p (C i) (C j) ∧
        (p/4 ≤ SparsePairs.density R (C i) (C j) ∨
          p/4 ≤ SparsePairs.density (H \ R) (C i) (C j)) := by
    have clean : ({i,j}:Finset (Fin t)) ∉ bad := by
      intro listed
      exact clear _ listed (Finset.insert_subset iS (Finset.singleton_subset_iff.mpr jS))
    have base := reg i (incl iS) j (incl jS) ne clean
    refine pair_colours H R sub (C i) (C j) p0 hε γ0 γhalf base ?_
    intro U uX W wY uSize wSize
    rw [size i] at uSize
    rw [size j] at wSize
    exact ambient U W (base.1.mono uX wY)
      (witnessScale.trans uSize) (witnessScale.trans wSize)
  have deliver (colour : Bool) (U : Finset (Fin t)) (subU : U ⊆ S) (count : U.card = 21)
      (quality : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
        SparsePairs.Regular (colourHost H R colour) (ε+2*γ) p (C i) (C j) ∧
          p/4 ≤ SparsePairs.density (colourHost H R colour) (C i) (C j)) :
      ∃ colour, ∃ W ⊆ T.image C, W.card = 21 ∧
        (∀ X ∈ W, X.card = b) ∧
        ∀ X ∈ W, ∀ Y ∈ W, X ≠ Y →
          SparsePairs.Regular (colourHost H R colour) (ε+2*γ) p X Y ∧
            p/4 ≤ SparsePairs.density (colourHost H R colour) X Y := by
    refine ⟨colour,U.image C,Finset.image_mono C (subU.trans incl),
      (Finset.card_image_of_injective U inj).trans count,?_,?_⟩
    · intro X hX
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
      exact size i
    · intro X hX Y hY ne
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hY
      exact quality i hi j hj (fun eq => ne (congrArg C eq))
  let paint (P : Finset (Fin t)) : Bool :=
    decide (∀ i ∈ P, ∀ j ∈ P, i ≠ j → p/4 ≤ SparsePairs.density R (C i) (C j))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose 21 21 paint S
      (number.symm ▸ ramsey) with blue | red
  · obtain ⟨U,subU,count,allBlue⟩ := blue
    refine deliver false U subU count ?_
    intro i hi j hj ne
    let pair : Finset (Fin t) := {i,j}
    have e : pair ⊆ U := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have n : pair.card = 2 := by simp [pair,ne]
    have no : ¬ p/4 ≤ SparsePairs.density R (C i) (C j) :=
      fun h => of_decide_eq_false (allBlue pair e n) ((pair_test R C i j _ ne).mpr h)
    obtain ⟨_,regular,dense⟩ := usable i (subU hi) j (subU hj) ne
    exact ⟨regular,dense.resolve_left no⟩
  · obtain ⟨U,subU,count,allRed⟩ := red
    refine deliver true U subU count ?_
    intro i hi j hj ne
    let pair : Finset (Fin t) := {i,j}
    have e : pair ⊆ U := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have n : pair.card = 2 := by simp [pair,ne]
    have heavy : p/4 ≤ SparsePairs.density R (C i) (C j) :=
      (pair_test R C i j _ ne).mp (of_decide_eq_true (allRed pair e n))
    exact ⟨(usable i (subU hi) j (subU hj) ne).1,heavy⟩

end SteinerBaseRegularCells

