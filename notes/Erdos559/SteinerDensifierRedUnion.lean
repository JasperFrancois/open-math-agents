import notes.Erdos559.SteinerLayerMultiplicity
import notes.Erdos559.SteinerUnionRate
import notes.Erdos559.SteinerSubcutTransfer

/-!
# Red density in the union of matching layers

The final counting step in Lemma 5.22 of Draganić and Petrova
(https://arxiv.org/abs/2207.05048) transfers red cut edges from individual
layers to their union. An unordered edge occurs in at most `d` layers, so
summing red cuts over any collection of layers costs at most this factor.

Given at least `λz/2` good layers and `β²m²p/32` red edges on a fixed cut
in each one, the union has at least `λzβ²m²p/320` such edges when `d ≤ 5`.
For two sets of size `m > 0`, `red_density` expresses the resulting density
using the exact union probability `1-(1-p)^z`.
-/

open Finset SimpleGraph SteinerLayerMultiplicity
open scoped BigOperators Classical

namespace SteinerDensifierRedUnion

/-- Count incidences between layers and cut edges in either order. -/
theorem sum_card_le_mult {I X : Type*} (layers : Finset I) (edges : I → Finset X)
    (allEdges : Finset X) (d : ℕ) (sub : ∀ i∈layers, edges i ⊆ allEdges)
    (mult : ∀ e∈allEdges, (layers.filter (fun i => e∈edges i)).card ≤ d) :
    (∑ i∈layers, (edges i).card) ≤ d*allEdges.card := by
  classical
  calc
    _ = ∑ i∈layers, ∑ e∈allEdges, (if e∈edges i then (1:ℕ) else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub i hi),
        Nat.cast_id]
    _ = ∑ e∈allEdges, (layers.filter (fun i => e∈edges i)).card := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _e∈allEdges,d := Finset.sum_le_sum mult
    _ = _ := by simp [Nat.mul_comm]

variable {I J V : Type*} [Fintype V]

omit [Fintype V] in
theorem layer_le_union (B : I → J → Finset V) (A : Finset (I × Finset J)) (i : I) :
    layerGraph B A i ≤ SteinerLayerCuts.graph B A := by
  intro x y he
  obtain ⟨present,ne⟩ := he
  obtain ⟨tag,hTag,hEdge⟩ := Finset.mem_biUnion.mp present
  exact ⟨Finset.mem_biUnion.mpr ⟨tag,(Finset.mem_filter.mp hTag).1,hEdge⟩,ne⟩

theorem sum_cut_le (B : I → J → Finset V) (A : Finset (I × Finset J)) (L good : Finset I)
    (sub : good ⊆ L) (R : SimpleGraph V) (X Y : Finset V) {d : ℕ}
    (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d) :
    (∑ i∈good, ((R ⊓ layerGraph B A i).interedges X Y).card) ≤
      d*((R ⊓ SteinerLayerCuts.graph B A).interedges X Y).card := by
  classical
  apply sum_card_le_mult
  · intro i _ edge inside
    rcases edge with ⟨x,y⟩
    rw [SimpleGraph.mk_mem_interedges_iff] at inside ⊢
    exact ⟨inside.1,inside.2.1,inside.2.2.1,layer_le_union B A i inside.2.2.2⟩
  · rintro ⟨x,y⟩ _
    refine (Finset.card_le_card ?_).trans (cap s(x,y))
    intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨inGood,inCut⟩ := hi
    rw [SimpleGraph.mk_mem_interedges_iff] at inCut
    apply Finset.mem_filter.mpr
    exact ⟨sub inGood,(layerGraph B A i).mem_edgeFinset.mpr inCut.2.2.2⟩

theorem edges_from_good (B : I → J → Finset V) (A : Finset (I × Finset J)) (L good : Finset I)
    (sub : good ⊆ L) (R : SimpleGraph V) (X Y : Finset V) {d : ℕ}
    (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d) (five : d ≤ 5)
    (m : ℕ) {fraction β p : ℝ} (hp : 0 ≤ p) (many : fraction*(L.card:ℝ)/2 ≤ good.card)
    (rich : ∀ i∈good, β^2*(m:ℝ)^2*p/32 ≤ (((R ⊓ layerGraph B A i).interedges X Y).card:ℝ)) :
    fraction*(L.card:ℝ)*β^2*(m:ℝ)^2*p/320 ≤
      (((R ⊓ SteinerLayerCuts.graph B A).interedges X Y).card:ℝ) := by
  let t : ℝ := β^2*(m:ℝ)^2*p/32
  have tpos : 0 ≤ t := by dsimp [t]; positivity
  have lo : (fraction*(L.card:ℝ)/2)*t ≤
      ∑ i∈good, (((R ⊓ layerGraph B A i).interedges X Y).card:ℝ) := calc
    _ ≤ (good.card:ℝ)*t := mul_le_mul_of_nonneg_right many tpos
    _ = ∑ _i∈good,t := by simp
    _ ≤ _ := Finset.sum_le_sum rich
  have up : (∑ i∈good, (((R ⊓ layerGraph B A i).interedges X Y).card:ℝ)) ≤
      5*(((R ⊓ SteinerLayerCuts.graph B A).interedges X Y).card:ℝ) := by
    exact_mod_cast (sum_cut_le B A L good sub R X Y cap).trans (Nat.mul_le_mul_right _ five)
  dsimp only [t] at lo
  linarith only [lo,up]

theorem edges_union_rate (B : I → J → Finset V) (A : Finset (I × Finset J)) (L good : Finset I)
    (sub : good ⊆ L) (R : SimpleGraph V) (X Y : Finset V) {d : ℕ}
    (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d) (five : d ≤ 5)
    (m : ℕ) {fraction β p : ℝ} (frac0 : 0 ≤ fraction) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (many : fraction*(L.card:ℝ)/2 ≤ good.card)
    (rich : ∀ i∈good, β^2*(m:ℝ)^2*p/32 ≤ (((R ⊓ layerGraph B A i).interedges X Y).card:ℝ)) :
    fraction*β^2*(m:ℝ)^2*SteinerUnionRate.unionRate L.card p/320 ≤
      (((R ⊓ SteinerLayerCuts.graph B A).interedges X Y).card:ℝ) := by
  have prob := sub_nonneg.mp (SteinerUnionRate.error_bounds L.card hp hp1).1
  have less := mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ fraction*β^2*(m:ℝ)^2/320)
  exact (by linarith only [less] : fraction*β^2*(m:ℝ)^2*SteinerUnionRate.unionRate L.card p/320 ≤
    fraction*(L.card:ℝ)*β^2*(m:ℝ)^2*p/320).trans (edges_from_good B A L good sub R X Y cap five m hp many rich)

/-- Actual global red-pair density on two cells of equal positive size. -/
theorem red_density (B : I → J → Finset V) (A : Finset (I × Finset J)) (L good : Finset I)
    (sub : good ⊆ L) (R : SimpleGraph V) (X Y : Finset V) {d : ℕ}
    (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d) (five : d ≤ 5)
    (m : ℕ) (hm : 0 < m) (xsize : X.card = m) (ysize : Y.card = m)
    {fraction β p : ℝ} (frac0 : 0 ≤ fraction) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (many : fraction*(L.card:ℝ)/2 ≤ good.card)
    (rich : ∀ i∈good, β^2*(m:ℝ)^2*p/32 ≤ (((R ⊓ layerGraph B A i).interedges X Y).card:ℝ)) :
    fraction*β^2*SteinerUnionRate.unionRate L.card p/320 ≤
      SparsePairs.density (R ⊓ SteinerLayerCuts.graph B A) X Y := by
  have count := edges_union_rate B A L good sub R X Y cap five m frac0 hp hp1 many rich
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have den : SparsePairs.density (R ⊓ SteinerLayerCuts.graph B A) X Y =
      (((R ⊓ SteinerLayerCuts.graph B A).interedges X Y).card:ℝ) / ((m:ℝ)*m) := by
    rw [SteinerSubcutTransfer.density_inst _ _ X Y, xsize, ysize]
  rw [den]
  apply (le_div_iff₀ (mul_pos mp mp)).mpr
  linarith only [count]

end SteinerDensifierRedUnion
