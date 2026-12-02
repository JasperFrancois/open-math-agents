import notes.Erdos559.SteinerReserveTail
import notes.Erdos559.SteinerCycleReserve
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Uniform upper cut bounds for the reserve cells

The cut used in the proof of Theorem 3.11 may have overlapping sides:
a vertex already placed in a primary cell may also be an anchor.
Each unordered edge contributes at most two ordered pairs to the cut.
The bound is uniform over all cuts and passes to all subgraphs.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerReserveGraph

variable {V : Type*}

noncomputable def orientations (U W : Finset V) (e : Sym2 V) : Finset (V × V) :=
  (U ×ˢ W).filter fun z => s(z.1,z.2) = e

theorem orientations_le_two (U W : Finset V) (e : Sym2 V) :
    (orientations U W e).card ≤ 2 := by
  induction e using Sym2.ind with
  | h a b =>
    have sub : orientations U W s(a,b) ⊆ {(a,b), (b,a)} := by
      intro z hz
      have eq := Sym2.eq_iff.mp (Finset.mem_filter.mp hz).2
      exact Finset.mem_insert.mpr (eq.imp (fun h => Prod.ext h.1 h.2) fun h =>
        Finset.mem_singleton.mpr (Prod.ext h.1 h.2))
    have cardPair : ({(a,b), (b,a)} : Finset (V × V)).card ≤ 2 := by
      simpa only [Finset.card_singleton] using (Finset.card_insert_le (a, b) ({(b, a)} : Finset (V × V)))
    exact (Finset.card_le_card sub).trans cardPair

theorem disjoint_fibers (U W : Finset V) (E : Finset (Sym2 V)) :
    (E : Set (Sym2 V)).PairwiseDisjoint (orientations U W) := by
  intro e _ f _ ne
  apply Finset.disjoint_left.mpr
  intro z he hf
  exact ne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)

theorem count_fibers (U W : Finset V) (E : Finset (Sym2 V)) :
    ((E.biUnion (orientations U W)).card) = ∑ e ∈ E, (orientations U W e).card :=
  Finset.card_biUnion (disjoint_fibers U W E)

theorem total_le (U W : Finset V) (E : Finset (Sym2 V)) :
    (∑ e ∈ E, (orientations U W e).card) ≤ U.card * W.card := by
  rw [← count_fibers, ← Finset.card_product]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..)

theorem realized_le (U W : Finset V) (A : Finset (Sym2 V)) :
    ((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card ≤
      ∑ e ∈ A, (orientations U W e).card := by
  rw [← count_fibers]
  apply Finset.card_le_card
  intro z hz
  rcases z with ⟨x,y⟩
  obtain ⟨hu, hw, edge⟩ := (fromEdgeSet (A : Set (Sym2 V))).mk_mem_interedges_iff.mp hz
  exact Finset.mem_biUnion.mpr ⟨s(x,y), edge.1,
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hw⟩, rfl⟩⟩

def Bad (p : ℝ) (U W : Finset V) (A : Finset (Sym2 V)) : Prop :=
  4*p*(U.card:ℝ)*(W.card:ℝ) < ((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card

theorem cut_tail (E : Finset (Sym2 V)) (U W : Finset V) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    eventMass E p (Bad p U W) ≤ Real.exp (-(p*(U.card:ℝ)*(W.card:ℝ))/6) := by
  let w (e : Sym2 V) := ((orientations U W e).card : ℝ) / 2
  let M := (U.card : ℝ) * W.card
  have fit (e : Sym2 V) (_ : e ∈ E) : 0 ≤ w e ∧ w e ≤ 1 := by
    have cap : ((orientations U W e).card : ℝ) ≤ 2 := by exact_mod_cast orientations_le_two U W e
    dsimp [w]
    exact ⟨by positivity, by linarith only [cap]⟩
  have bound : ∑ e ∈ E, w e ≤ M := by
    have cap : (∑ e ∈ E, ((orientations U W e).card : ℝ)) ≤ M := by
      dsimp [M]
      exact_mod_cast total_le U W E
    have half : (∑ e ∈ E, w e) = (∑ e ∈ E, ((orientations U W e).card : ℝ))/2 := by
      simp only [w, div_eq_mul_inv, Finset.sum_mul]
    rw [half]
    have m0 : 0 ≤ M := by dsimp [M]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith only [cap, m0]
  have major : eventMass E p (Bad p U W) ≤
      eventMass E p (fun A => 2*p*M ≤ ∑ e ∈ A, w e) := by
    apply event_mono E hp hp1
    intro A _ bad
    have cut : ((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card ≤
        ∑ e ∈ A, (orientations U W e).card := realized_le U W A
    have cutR : (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ) ≤
        ∑ e ∈ A, ((orientations U W e).card : ℝ) := by exact_mod_cast cut
    have hb : 4*p*(U.card:ℝ)*(W.card:ℝ) <
        (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ) := bad
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    dsimp [M]
    linarith only [hb, cutR]
  rw [event_upperMass] at major
  have tail := SteinerReserveTail.upper_from_mean_bound E w hp hp1
    (show 0 ≤ M from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fit bound
  exact (major.trans tail).trans_eq (congrArg Real.exp (by dsimp [M]; ring))

/-- The good event supplies the cut bound for all anchor sets and all
linear-sized occupied reservoirs simultaneously. -/
def Good [Fintype V] (p K α : ℝ) (A : Finset (Sym2 V)) : Prop :=
  ∀ U W : Finset V, K ≤ p*(U.card:ℝ) → α*(Fintype.card V:ℝ) ≤ W.card →
    ¬ Bad p U W A

theorem failure_mass [Fintype V] (E : Finset (Sym2 V)) {p K α : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ α) (budget : 6*(Real.log 4 + 1) ≤ K*α) :
    eventMass E p (fun A => ¬ Good p K α A) ≤ Real.exp (-(Fintype.card V:ℝ)) := by
  refine (event_mono E hp hp1 ?_).trans
    (SteinerReserveTail.all_cuts E (Bad p) hp hp1 ha budget (fun U W => cut_tail E U W hp hp1))
  intro A _ failed
  by_contra! h
  exact failed h

/-- Pad an occupied set to the prescribed linear size. The resulting cut
bound applies to every subgraph of the sampled host. -/
theorem padded_cut [Fintype V] {p K α : ℝ} (hp : 0 < p) (A : Finset (Sym2 V))
    (good : Good p K α A) (G : SimpleGraph V) (sub : G ≤ fromEdgeSet (A : Set (Sym2 V)))
    (used : Finset V) {m : ℕ} (size : used.card ≤ m)
    (room : m ≤ Fintype.card V) (linear : α * (Fintype.card V : ℝ) ≤ m)
    (U : Finset V) (anchors : ⌈K/p⌉₊ ≤ U.card) :
    ((G.interedges U used).card : ℝ) ≤ (4*p*m) * U.card := by
  obtain ⟨W, subW, _, cardW⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ used) size (by simpa using room)
  have cut : G.interedges U used ⊆ (fromEdgeSet (A : Set (Sym2 V))).interedges U W := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,hxy⟩ := G.mk_mem_interedges_iff.mp he
    exact (fromEdgeSet (A : Set (Sym2 V))).mk_mem_interedges_iff.mpr ⟨hx,subW hy,sub hxy⟩
  have count : ((G.interedges U used).card : ℝ) ≤
      (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card cut
  have many : K ≤ p*(U.card : ℝ) := by
    simpa only [mul_comm p] using (div_le_iff₀ hp).mp (Nat.ceil_le.mp anchors)
  have top : (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ) ≤
      4*p*(U.card:ℝ)*(W.card:ℝ) := le_of_not_gt (good U W many (cardW.symm ▸ linear))
  refine count.trans (top.trans_eq ?_)
  rw [cardW]
  ring

/-- The good random-graph event supplies the deterministic reserve bound,
including when anchors are themselves in the occupied primary cells. -/
theorem reserve_bound [Fintype V] {p K α : ℝ} (hp : 0 < p) (hK : 0 < K)
    (A : Finset (Sym2 V)) (good : Good p K α A)
    (G : SimpleGraph V) (sub : G ≤ fromEdgeSet (A : Set (Sym2 V)))
    (used : Finset V) {m : ℕ} (size : used.card ≤ m) (room : m ≤ Fintype.card V)
    (linear : α * (Fintype.card V : ℝ) ≤ m)
    {I : Type*} (fallback : Finset I) (anchor : I → V) (copies : ℕ)
    {perAnchor : ℝ} (small : 4*p*m < perAnchor)
    (overload : ∀ i ∈ fallback, perAnchor ≤ ((SteinerRegularTrimming.links G (anchor i) used).card : ℝ))
    (fiber : ∀ x ∈ fallback.image anchor, (fallback.filter fun a => anchor a = x).card ≤ copies) :
    fallback.card ≤ copies * (⌈K/p⌉₊ - 1) :=
  (SteinerCycleReserve.fallback_bound G used fallback anchor ⌈K/p⌉₊ copies
    (Nat.ceil_pos.mpr (div_pos hK hp)) small
    (padded_cut hp A good G sub used size room linear) overload fiber).2

end SteinerReserveGraph
