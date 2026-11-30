import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Edge budget of an embedded union of third-power blow-ups

The graph in Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum
degree three*, Definition 5.14, adds embedded independent-fibre blow-ups to a
base graph. Lemma 5.15 bounds the resulting number of unordered edges.
See https://arxiv.org/abs/2207.05048.

`SteinerHostBudget.lemma515` is the deterministic implication used in that
probabilistic result. For fixed `C > 0` and `δ > 0`, the hypotheses bound
the base edge count, the number of layers, and the maximum degree in each
layer. The layer sizes are bounded by their given embeddings into the host.
Different embedded layers may overlap.
-/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace CubeBlowup

variable {V : Type*}

/-- Distinct vertices at walk distance at most three. -/
def cube (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ p : G.Walk x y, p.length ≤ 3
  symm := ⟨by
    rintro x y ⟨h, p, hl⟩
    exact ⟨h.symm, p.reverse, by simpa using hl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The vertices reachable by some walk of exactly the given length. -/
noncomputable def layer [Fintype V] (G : SimpleGraph V) : ℕ → V → Finset V
  | 0, x => {x}
  | n+1, x => (G.neighborFinset x).biUnion (layer G n)

theorem mem_layer [Fintype V] {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    y ∈ layer G p.length x := by
  induction p with
  | nil => simp [layer]
  | cons h p ih =>
    exact Finset.mem_biUnion.mpr ⟨_,(G.mem_neighborFinset _ _).mpr h,ih⟩

theorem layer_bound [Fintype V] (G : SimpleGraph V) {D : ℕ} (hd : G.maxDegree ≤ D)
    (n : ℕ) (x : V) : (layer G n x).card ≤ D^n := by
  induction n generalizing x with
  | zero => simp [layer]
  | succ n ih =>
    calc
      _ ≤ (G.neighborFinset x).card * D^n :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => ih y)
      _ ≤ D * D^n := Nat.mul_le_mul_right _ ((G.degree_le_maxDegree x).trans hd)
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem cube_degree [Fintype V] (G : SimpleGraph V) {D : ℕ} (hd : G.maxDegree ≤ D)
    (x : V) : (cube G).degree x ≤ 3*D^3 := by
  have sub : (cube G).neighborFinset x ⊆ layer G 1 x ∪ (layer G 2 x ∪ layer G 3 x) := by
    intro y hy
    obtain ⟨hne,p,hp⟩ := ((cube G).mem_neighborFinset x y).mp hy
    have nonzero : p.length ≠ 0 := fun h => hne (SimpleGraph.Walk.eq_of_length_eq_zero h)
    have cases : p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by omega
    have h := mem_layer p
    rcases cases with hl | hl | hl <;> rw [hl] at h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (layer G 1 x).card + (layer G 2 x ∪ layer G 3 x).card := Finset.card_union_le ..
    _ ≤ (layer G 1 x).card + ((layer G 2 x).card + (layer G 3 x).card) :=
      Nat.add_le_add_left (Finset.card_union_le ..) _
    _ ≤ D^1 + (D^2+D^3) := Nat.add_le_add (layer_bound G hd 1 x)
      (Nat.add_le_add (layer_bound G hd 2 x) (layer_bound G hd 3 x))
    _ ≤ 3*D^3 := by
      rcases Nat.eq_zero_or_pos D with rfl | pos
      · decide
      · have h1 := Nat.pow_le_pow_right pos (by decide : 1 ≤ 3)
        have h2 := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
        omega

theorem twice_cube_edges [Fintype V] (G : SimpleGraph V) {D : ℕ} (hd : G.maxDegree ≤ D) :
    2*(cube G).edgeSet.ncard ≤ 3*Fintype.card V*D^3 := by
  rw [Set.ncard_eq_toFinset_card']
  change 2*(cube G).edgeFinset.card ≤ _
  rw [← (cube G).sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ ∑ _x : V, 3*D^3 := Finset.sum_le_sum fun x _ => cube_degree G hd x
    _ = _ := by simp; ring

/-- Adjacent base vertices give complete bipartite fibres; each individual fibre is independent. -/
def blowup (C : ℕ) (G : SimpleGraph V) : SimpleGraph (V × Fin C) := G.comap Prod.fst

theorem blowup_degree [Fintype V] (C : ℕ) (G : SimpleGraph V) (x : V × Fin C) :
    (blowup C G).degree x = C*G.degree x.1 := by
  have nb : (blowup C G).neighborFinset x = G.neighborFinset x.1 ×ˢ (Finset.univ : Finset (Fin C)) := by
    ext ⟨w,i⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp [blowup]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, nb, Finset.card_product]
  simp [Nat.mul_comm]

theorem blowup_edges [Fintype V] (C : ℕ) (G : SimpleGraph V) :
    (blowup C G).edgeSet.ncard = C^2*G.edgeSet.ncard := by
  have h : 2*(blowup C G).edgeFinset.card = C^2*(2*G.edgeFinset.card) := calc
    _ = ∑ p : V × Fin C, (blowup C G).degree p := (blowup C G).sum_degrees_eq_twice_card_edges.symm
    _ = ∑ v : V, ∑ i : Fin C, (blowup C G).degree (v,i) := Fintype.sum_prod_type _
    _ = ∑ v : V, C*(C*G.degree v) := Finset.sum_congr rfl fun v _ => by
      simp only [blowup_degree]
      change (∑ _i : Fin C, C*G.degree v) = C*(C*G.degree v)
      simp
    _ = C*(C*(∑ v, G.degree v)) := by simp only [Finset.mul_sum]
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges]; ring
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change (blowup C G).edgeFinset.card = C^2*G.edgeFinset.card
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [h]
  ring

theorem twice_blown_cube_edges [Fintype V] (C : ℕ) (G : SimpleGraph V) {D : ℕ}
    (hd : G.maxDegree ≤ D) :
    2*(blowup C (cube G)).edgeSet.ncard ≤ C^2*(3*Fintype.card V*D^3) := by
  rw [blowup_edges, Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (twice_cube_edges G hd)

theorem union_edges {I : Type*} [Fintype V] (A : I → SimpleGraph V) (s : Finset I) :
    (s.sup A).edgeSet.ncard ≤ ∑ i ∈ s, (A i).edgeSet.ncard := by
  induction s using Finset.induction_on with
  | empty => simp [SimpleGraph.edgeSet_bot]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, SimpleGraph.edgeSet_sup]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

end CubeBlowup


open Real Filter Asymptotics

namespace HostBudget

theorem absorb_log_cube (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 + M*(log (n:ℝ))^3 ≤ (n:ℝ)^δ := by
  have little := (isLittleO_log_rpow_rpow_atTop (3:ℝ) hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := little.bound (by positivity : 0 < 1/(2*M))
  have big := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [small, big, eventually_ge_atTop (1:ℕ)] with n hs hb hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have logpos := Real.log_nonneg hn1
  have np := Real.rpow_nonneg (Nat.cast_nonneg n) δ
  have hsmall : (log (n:ℝ))^3 ≤ (1/(2*M))*(n:ℝ)^δ := by
    simpa only [Function.comp_apply, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg logpos 3), abs_of_nonneg np] using hs
  have h2 : 2*M * ((log (n:ℝ))^3) ≤ (n:ℝ)^δ := by
    calc
      _ ≤ (2*M)*((1/(2*M))*(n:ℝ)^δ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by field_simp
  change 2 ≤ (n:ℝ)^δ at hb
  nlinarith

theorem edge_sum (C δ : ℝ) (hC : 0<C) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (base z layer : ℝ),
      0 ≤ z → 0 ≤ layer →
      base ≤ (n:ℝ)^2 * (n:ℝ)^(δ-1/2) →
      z ≤ 2*(n:ℝ)*(n:ℝ)^(δ-1/2)/C →
      layer ≤ 24*C^2*n*(log n)^3 →
      base+z*layer ≤ (n:ℝ)^(3/2+2*δ:ℝ) := by
  filter_upwards [absorb_log_cube (48*C) δ (by positivity) hδ,
    eventually_ge_atTop (1:ℕ)] with n absorb hn
  intro base z layer hz hl hb hcount hlayer
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have lp : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have den : (n:ℝ)^2*(n:ℝ)^(δ-1/2) = (n:ℝ)^(3/2+δ:ℝ) := by
    rw [← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_add hpos]
    congr 1
    ring
  calc
    _ ≤ (n:ℝ)^2*(n:ℝ)^(δ-1/2) + (2*(n:ℝ)*(n:ℝ)^(δ-1/2)/C)*(24*C^2*n*(log n)^3) :=
      add_le_add hb (mul_le_mul hcount hlayer hl (by positivity))
    _ = ((n:ℝ)^2*(n:ℝ)^(δ-1/2))*(1+48*C*(log n)^3) := by field_simp; ring
    _ ≤ (n:ℝ)^(3/2+δ:ℝ)*(n:ℝ)^δ := by
      rw [den]
      exact mul_le_mul_of_nonneg_left absorb (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos]; congr 1; ring

end HostBudget

namespace SteinerHostBudget

open CubeBlowup

universe u v w

/-- The contribution from a graph on one matching of blocks. -/
def layerGraph {V U : Type*} (C : ℕ) (G : SimpleGraph U) (embed : U × Fin C ↪ V) : SimpleGraph V :=
  (blowup C (cube G)).map embed

/-- The base graph together with the embedded auxiliary layers. -/
def host {I V : Type*} {U : I → Type*} (C : ℕ) (base : SimpleGraph V)
    (layers : Finset I) (G : ∀ i, SimpleGraph (U i)) (embed : ∀ i, U i × Fin C ↪ V) :
    SimpleGraph V :=
  base ⊔ layers.sup fun i => layerGraph C (G i) (embed i)

theorem mapped_edges {U V : Type*} (G : SimpleGraph U) (embed : U ↪ V) :
    (G.map embed).edgeSet.ncard = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ embed.sym2Map.injective]

theorem host_edge_sum {I V : Type*} [Fintype V] {U : I → Type*} (C : ℕ)
    (base : SimpleGraph V) (layers : Finset I) (G : ∀ i, SimpleGraph (U i))
    (embed : ∀ i, U i × Fin C ↪ V) :
    (host C base layers G embed).edgeSet.ncard ≤
      base.edgeSet.ncard + ∑ i ∈ layers, (layerGraph C (G i) (embed i)).edgeSet.ncard := by
  rw [host, SimpleGraph.edgeSet_sup]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (union_edges _ _) _)

theorem layer_bound_real {U V : Type*} [Fintype U] [Fintype V] (C : ℕ) (hC : 0 < C)
    (G : SimpleGraph U) (embed : U × Fin C ↪ V) (n : ℕ) (order : Fintype.card V = n)
    (hn : 1 ≤ n) (degree : (G.maxDegree : ℝ) ≤ 2*log n) :
    ((layerGraph C G embed).edgeSet.ncard : ℝ) ≤ 24*(C:ℝ)^2*n*(log n)^3 := by
  have room : Fintype.card U * C ≤ n := by
    simpa only [Fintype.card_prod, Fintype.card_fin, order] using Fintype.card_le_of_embedding embed
  have nU : Fintype.card U ≤ n := (show Fintype.card U ≤ Fintype.card U * C by
    simpa using Nat.mul_le_mul_left (Fintype.card U) hC).trans room
  have nU' : (Fintype.card U : ℝ) ≤ n := by exact_mod_cast nU
  have bounded := twice_blown_cube_edges C G (D := G.maxDegree) le_rfl
  have edge : (blowup C (cube G)).edgeSet.ncard ≤ C^2*(3*Fintype.card U*G.maxDegree^3) := by omega
  have logpos : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [layerGraph, mapped_edges]
  calc
    _ ≤ (C:ℝ)^2*(3*(Fintype.card U:ℝ)*(G.maxDegree:ℝ)^3) := by exact_mod_cast edge
    _ ≤ (C:ℝ)^2*(3*(n:ℝ)*(2*log n)^3) := by gcongr
    _ = _ := by ring

/-- The deterministic edge-budget conclusion of Lemma 5.15. The asymptotic
threshold depends only on the fixed fibre size and `δ`. -/
theorem lemma515 (C : ℕ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type u) (V : Type v) [Fintype V] (U : I → Type w)
      [∀ i, Fintype (U i)] (base : SimpleGraph V) (layers : Finset I)
      (G : ∀ i, SimpleGraph (U i)) (embed : ∀ i, U i × Fin C ↪ V),
      Fintype.card V = n →
      (base.edgeSet.ncard : ℝ) ≤ (n:ℝ)^2 * (n:ℝ)^(δ-1/2) →
      (layers.card : ℝ) ≤ 2*(n:ℝ)*(n:ℝ)^(δ-1/2)/C →
      (∀ i ∈ layers, ((G i).maxDegree : ℝ) ≤ 2*log n) →
      ((host C base layers G embed).edgeSet.ncard : ℝ) ≤ (n:ℝ)^(3/2+2*δ : ℝ) := by
  have cpos : 0 < (C:ℝ) := by exact_mod_cast hC
  filter_upwards [HostBudget.edge_sum C δ cpos hδ, eventually_ge_atTop (1:ℕ)] with n absorb hn
  intro I V _ U _ base layers G embed order baseBound layerCount degrees
  let bound : ℝ := 24*(C:ℝ)^2*n*(log n)^3
  have logpos : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have graphCount : ((host C base layers G embed).edgeSet.ncard : ℝ) ≤
      base.edgeSet.ncard + ∑ i ∈ layers, ((layerGraph C (G i) (embed i)).edgeSet.ncard : ℝ) := by
    exact_mod_cast host_edge_sum C base layers G embed
  calc
    _ ≤ base.edgeSet.ncard + ∑ i ∈ layers, ((layerGraph C (G i) (embed i)).edgeSet.ncard : ℝ) := graphCount
    _ ≤ base.edgeSet.ncard + ∑ _i ∈ layers, bound := add_le_add le_rfl
      (Finset.sum_le_sum fun i hi => layer_bound_real C hC (G i) (embed i) n order hn (degrees i hi))
    _ = base.edgeSet.ncard + (layers.card:ℝ)*bound := by simp
    _ ≤ _ := absorb _ _ bound (Nat.cast_nonneg _) (by dsimp [bound]; positivity)
      baseBound layerCount le_rfl

end SteinerHostBudget