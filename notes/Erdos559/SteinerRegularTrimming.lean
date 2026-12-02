import notes.Erdos559.SteinerSubcutTransfer
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Minimum degree after simultaneous trimming

A quantitative form of Lemma 3.8 of Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). In the sparse setting it is important
to test a vertex against the current trimmed neighboring cells. Deleting
a small fraction of a cell may remove most neighbors of a particular vertex.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerRegularTrimming

variable {V I : Type*}

noncomputable def links (G : SimpleGraph V) (x : V) (S : Finset V) : Finset V :=
  S.filter (G.Adj x)

theorem links_mono (G : SimpleGraph V) (x : V) {S T : Finset V} (h : S ⊆ T) :
    links G x S ⊆ links G x T := by
  intro y hy
  obtain ⟨hyS, adj⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h hyS, adj⟩

theorem sum_links (G : SimpleGraph V) (U W : Finset V) :
    (∑ x ∈ U, (links G x W).card) = (G.interedges U W).card := by
  let row (x : V) := (links G x W).map ⟨Prod.mk x, fun a b eq => congrArg Prod.snd eq⟩
  have separate : (U : Set V).PairwiseDisjoint row := by
    intro x _ y _ ne
    apply Finset.disjoint_left.mpr
    intro z zx zy
    obtain ⟨a, _, eqA⟩ := Finset.mem_map.mp zx
    obtain ⟨b, _, eqB⟩ := Finset.mem_map.mp zy
    exact ne (congrArg Prod.fst (eqA.trans eqB.symm))
  have union : U.biUnion row = G.interedges U W := by
    ext z
    cases z with
    | mk x y =>
      constructor
      · intro h
        obtain ⟨a, ha, hz⟩ := Finset.mem_biUnion.mp h
        obtain ⟨b, hb, eq⟩ := Finset.mem_map.mp hz
        change (a,b) = (x,y) at eq
        cases eq
        obtain ⟨inW, adj⟩ := Finset.mem_filter.mp hb
        exact G.mk_mem_interedges_iff.mpr ⟨ha, inW, adj⟩
      · intro h
        obtain ⟨hx, hy, adj⟩ := G.mk_mem_interedges_iff.mp h
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,adj⟩, rfl⟩⟩
  rw [← union, Finset.card_biUnion separate]
  simp [row]

/-- Any reasonably large remaining neighbor cell rules out a large set of
vertices which have too few links into it. -/
theorem rare_low_degree (G : SimpleGraph V) (X Y U W : Finset V)
    {ε p d : ℝ} (he : 0 < ε) (heHalf : ε ≤ 1/2) (dp : 0 ≤ d)
    (room : ε * p ≤ d / 4) (reg : SparsePairs.Regular G ε p X Y)
    (dense : d ≤ SparsePairs.density G X Y)
    (subU : U ⊆ X) (subW : W ⊆ Y)
    (retain : (3/4 : ℝ) * Y.card ≤ W.card)
    (low : ∀ x ∈ U, ((links G x W).card : ℝ) < d / 2 * Y.card) :
    (U.card : ℝ) ≤ ε * X.card := by
  by_contra! contra
  have up : (0 : ℝ) < U.card := by
    exact (mul_nonneg he.le (Nat.cast_nonneg X.card)).trans_lt contra
  have ine : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast up)
  obtain ⟨x, hx⟩ := ine
  have yp : 0 < (Y.card : ℝ) := by
    by_contra! hy
    exact (not_lt_of_ge (Nat.cast_nonneg (links G x W).card))
      ((low x hx).trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy))
  have wp : 0 < (W.card : ℝ) := (mul_pos (by norm_num) yp).trans_le retain
  have enoughW : ε * (Y.card : ℝ) ≤ W.card :=
    (mul_le_mul_of_nonneg_right (by linarith : ε ≤ 3/4) yp.le).trans retain
  have dens : 3*d/4 ≤ SparsePairs.density G U W := by
    have closeness := (abs_le.mp (reg.2 U subU W subW contra.le enoughW)).1
    linarith only [room, dense, closeness]
  have sums : ((G.interedges U W).card : ℝ) < (U.card : ℝ) * (d/2*Y.card) := by
    rw [← sum_links, Nat.cast_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty ⟨x,hx⟩ low
  have accumulation : (3*d/4) * ((U.card : ℝ)*W.card) ≤ ((G.interedges U W).card : ℝ) := by
    apply (le_div_iff₀ (mul_pos up wp)).mp
    rwa [SteinerSubcutTransfer.density_inst G (fun a b => Classical.propDecidable (G.Adj a b)) U W] at dens
  have product := mul_le_mul_of_nonneg_left retain (show 0 ≤ (3*d/4)*(U.card : ℝ) by positivity)
  have nonneg : 0 ≤ d * U.card * Y.card := by positivity
  nlinarith only [sums, accumulation, product, nonneg]

set_option maxHeartbeats 850000 in
/-- Simultaneous pruning preserves at least a `1 - D * ε` fraction of
every cell and gives all required minimum degrees into the pruned cells. -/
theorem trim [Fintype I] (H : SimpleGraph I) (G : SimpleGraph V) (V₀ : I → Finset V)
    (D : ℕ) {ε p d : ℝ} (he : 0 < ε) (heHalf : ε ≤ 1/2) (dp : 0 ≤ d)
    (room : ε * p ≤ d / 4) (budget : (D : ℝ) * ε ≤ 1/4)
    (degree : ∀ i, H.degree i ≤ D)
    (reg : ∀ ⦃i j⦄, H.Adj i j → SparsePairs.Regular G ε p (V₀ i) (V₀ j))
    (dense : ∀ ⦃i j⦄, H.Adj i j → d ≤ SparsePairs.density G (V₀ i) (V₀ j)) :
    ∃ W : I → Finset V, (∀ i, W i ⊆ V₀ i ∧ (1 - (D : ℝ)*ε)*(V₀ i).card ≤ (W i).card) ∧
      ∀ ⦃i j⦄, H.Adj i j → ∀ x ∈ W i,
        d / 2 * (V₀ j).card ≤ ((links G x (W j)).card : ℝ) := by
  let cutoff (j : I) := d / 2 * ((V₀ j).card : ℝ)
  let admissible (W : I → Finset V) :=
    (∀ i, W i ⊆ V₀ i) ∧
    (∀ i, (((V₀ i) \ W i).card : ℝ) ≤ (D : ℝ)*ε*(V₀ i).card) ∧
    ∀ i, ∀ x ∈ (V₀ i) \ W i, ∃ j, H.Adj i j ∧ ((links G x (W j)).card : ℝ) < cutoff j
  have original : admissible V₀ := by
    refine ⟨fun _ => Finset.Subset.rfl, ?_, ?_⟩
    · intro i
      simpa only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] using
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) he.le) (Nat.cast_nonneg (V₀ i).card))
    · intro i x hx
      simp only [Finset.sdiff_self, Finset.notMem_empty] at hx
  have existsSize : ∃ n : ℕ, ∃ W, admissible W ∧ (∑ i, (W i).card) = n :=
    ⟨_, V₀, original, rfl⟩
  obtain ⟨W, hW, hmin⟩ := Nat.find_spec existsSize
  obtain ⟨sub, keep, reasons⟩ := hW
  have retained (i : I) : (1 - (D : ℝ)*ε)*(V₀ i).card ≤ ((W i).card : ℝ) := by
    have split : ((((V₀ i) \ W i).card : ℝ) + (W i).card) = (V₀ i).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (sub i)
    nlinarith only [split, keep i]
  refine ⟨W, fun i => ⟨sub i, retained i⟩, ?_⟩
  intro i j adj x hx
  by_contra! hlow
  let Z := Function.update W i ((W i).erase x)
  have changeAt : Z i = (W i).erase x := Function.update_self ..
  have changeAway {k : I} (hne : k ≠ i) : Z k = W k := Function.update_of_ne hne ..
  have shrink (k : I) : Z k ⊆ W k := by
    by_cases ki : k = i
    · subst k
      rw [changeAt]
      exact Finset.erase_subset _ _
    · rw [changeAway ki]
  have subZ (k : I) : Z k ⊆ V₀ k := (shrink k).trans (sub k)
  have newReasons (k : I) (v : V) (hv : v ∈ (V₀ k) \ Z k) :
      ∃ l, H.Adj k l ∧ ((links G v (Z l)).card : ℝ) < cutoff l := by
    obtain ⟨inV, notZ⟩ := Finset.mem_sdiff.mp hv
    have mono (l : I) : ((links G v (Z l)).card : ℝ) ≤ ((links G v (W l)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (links_mono G v (shrink l))
    by_cases inW : v ∈ W k
    · have ki : k = i := by
        by_contra nk
        exact notZ (changeAway nk ▸ inW)
      subst k
      have vx : v = x := by
        by_contra nv
        rw [changeAt] at notZ
        exact notZ (Finset.mem_erase.mpr ⟨nv, inW⟩)
      subst v
      exact ⟨j, adj, (mono j).trans_lt hlow⟩
    · obtain ⟨l, adj', low'⟩ := reasons k v (Finset.mem_sdiff.mpr ⟨inV,inW⟩)
      exact ⟨l, adj', (mono l).trans_lt low'⟩
  have keepZ (k : I) : (((V₀ k) \ Z k).card : ℝ) ≤ (D : ℝ)*ε*(V₀ k).card := by
    by_cases ki : k = i
    · subst k
      let S := (V₀ i) \ Z i
      let bad (l : I) := S.filter fun v => ((links G v (Z l)).card : ℝ) < cutoff l
      have cover : S ⊆ (H.neighborFinset i).biUnion bad := by
        intro v hv
        obtain ⟨l, e, low⟩ := newReasons i v hv
        exact Finset.mem_biUnion.mpr ⟨l, (H.mem_neighborFinset i l).2 e,
          Finset.mem_filter.mpr ⟨hv, low⟩⟩
      have few (l : I) (hl : l ∈ H.neighborFinset i) : ((bad l).card : ℝ) ≤ ε*(V₀ i).card := by
        have e := (H.mem_neighborFinset i l).mp hl
        have lne : l ≠ i := (H.ne_of_adj e).symm
        have large : (3/4 : ℝ)*(V₀ l).card ≤ ((Z l).card : ℝ) := by
          rw [changeAway lne]
          refine le_trans ?_ (retained l)
          exact mul_le_mul_of_nonneg_right (by linarith only [budget]) (Nat.cast_nonneg _)
        exact rare_low_degree G (V₀ i) (V₀ l) (bad l) (Z l) he heHalf dp room (reg e) (dense e)
          ((Finset.filter_subset ..).trans Finset.sdiff_subset) (subZ l) large
          (fun v hv => (Finset.mem_filter.mp hv).2)
      have count : (S.card : ℝ) ≤ ∑ l ∈ H.neighborFinset i, ((bad l).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
      have hDegree : ((H.neighborFinset i).card : ℝ) ≤ D := by exact_mod_cast degree i
      calc
        _ ≤ _ := count
        _ ≤ ∑ _l ∈ H.neighborFinset i, ε * ((V₀ i).card : ℝ) := Finset.sum_le_sum few
        _ = ((H.neighborFinset i).card : ℝ) * (ε * (V₀ i).card) := by simp
        _ ≤ (D : ℝ) * (ε * (V₀ i).card) :=
          mul_le_mul_of_nonneg_right hDegree (mul_nonneg he.le (Nat.cast_nonneg _))
        _ = _ := by ring
    · rw [changeAway ki]
      exact keep k
  have lt : (∑ k, (Z k).card) < ∑ k, (W k).card := by
    apply Finset.sum_lt_sum (fun k _ => Finset.card_le_card (shrink k))
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [changeAt]
    exact Finset.card_erase_lt_of_mem hx
  have minimum : Nat.find existsSize ≤ ∑ k, (Z k).card :=
    Nat.find_min' existsSize ⟨Z, ⟨subZ, keepZ, newReasons⟩, rfl⟩
  omega

private theorem degree_below_card [Fintype I] (H : SimpleGraph I) (i : I) :
    H.degree i < Fintype.card I := H.degree_lt_card_verts i

/-- The 21-cell form used for the tree cell and the twenty cycle cells.
The trimmed pairs remain regular and retain their density up to the
usual slicing loss. -/
theorem trim_21 (G : SimpleGraph V) (V₀ : Fin 21 → Finset V)
    {ε p d : ℝ} (he : 0 < ε) (dp : 0 ≤ d) (hp : 0 ≤ p)
    (room : ε * p ≤ d / 4) (budget : 20 * ε ≤ 1/4)
    (reg : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular G ε p (V₀ i) (V₀ j))
    (dense : ∀ ⦃i j⦄, i ≠ j → d ≤ SparsePairs.density G (V₀ i) (V₀ j)) :
    ∃ W : Fin 21 → Finset V,
      (∀ i, W i ⊆ V₀ i ∧ (3/4 : ℝ) * (V₀ i).card ≤ (W i).card) ∧
      ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular G (2*ε) p (W i) (W j) ∧
        d - ε*p ≤ SparsePairs.density G (W i) (W j) ∧
        ∀ x ∈ W i, d/2 * (V₀ j).card ≤ ((links G x (W j)).card : ℝ) := by
  let H : SimpleGraph (Fin 21) := ⊤
  have heHalf : ε < 1/2 := by linarith only [budget]
  obtain ⟨W, sub, links⟩ := trim H G V₀ 20 he heHalf.le dp room
    (by simpa only [Nat.cast_ofNat] using budget)
    (by
      intro i
      have lt := degree_below_card H i
      norm_num at lt
      omega)
    (fun {_ _} h => reg (H.ne_of_adj h)) (fun {_ _} h => dense (H.ne_of_adj h))
  have keep (i : Fin 21) : (3/4 : ℝ)*(V₀ i).card ≤ ((W i).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num; linarith only [budget]) (Nat.cast_nonneg _))
      |>.trans (sub i).2
  have halves (i : Fin 21) : (1/2 : ℝ)*(V₀ i).card ≤ ((W i).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1/2 : ℝ) ≤ 3/4) (Nat.cast_nonneg _)).trans (keep i)
  refine ⟨W, fun i => ⟨(sub i).1, keep i⟩, ?_⟩
  intro i j ne
  obtain ⟨regular, close⟩ := SparsePairs.slicing G he heHalf (le_rfl (a := (1/2 : ℝ))) hp (reg ne)
    (sub i).1 (sub j).1 (halves i) (halves j)
  have lower := (abs_le.mp close).1
  have start := dense ne
  refine ⟨?_, by linarith only [lower, start], links (show H.Adj i j from ne)⟩
  convert regular using 2
  ring

end SteinerRegularTrimming
