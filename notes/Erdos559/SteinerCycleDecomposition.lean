import notes.Erdos559.SteinerCycleProcess
import notes.Erdos559.SteinerCycleColors
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Disjoint induced cycles and the remaining core

The combinatorial part of Lemma 4.4 of Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). Take a maximal family of disjoint
long induced cycles. The remaining graph has no such cycle, and
any order of the removed cycles gives at most one earlier neighbor
for each cycle vertex in a subcubic graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerCycleDecomposition

variable {F : Type*}

def LongCycle (T : SimpleGraph F) (minimum : ℕ) (S : Finset F) : Prop :=
  ∃ k, minimum ≤ k ∧ 3 ≤ k ∧ Nonempty ((T.induce (S : Set F)) ≃g cycleGraph k)

theorem nonempty_of_cycle {T : SimpleGraph F} {minimum : ℕ} {S : Finset F}
    (cycle : LongCycle T minimum S) : S.Nonempty := by
  obtain ⟨k,_,large,⟨iso⟩⟩ := cycle
  let a := iso.symm (⟨0, by omega⟩ : Fin k)
  exact ⟨a.val, a.property⟩

theorem two_inside [Fintype F] {T : SimpleGraph F} {minimum : ℕ} {S : Finset F}
    (cycle : LongCycle T minimum S) (v : F) (hv : v ∈ S) :
    (T.neighborFinset v ∩ S).card = 2 := by
  obtain ⟨k,_,large,⟨iso⟩⟩ := cycle
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
  let x : ↥S := ⟨v,hv⟩
  let lift : Fin (j+3) ↪ F :=
    ⟨fun z => (iso.symm z).val, fun _ _ h => iso.symm.injective (Subtype.ext h)⟩
  have eq : ((cycleGraph (j+3)).neighborFinset (iso x)).map lift = T.neighborFinset v ∩ S := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      have edge := (SimpleGraph.Iso.map_adj_iff (SimpleGraph.Iso.symm iso)).mpr
        ((cycleGraph (j+3)).mem_neighborFinset _ _ |>.mp hz)
      rw [RelIso.symm_apply_apply] at edge
      exact Finset.mem_inter.mpr ⟨(T.mem_neighborFinset v _).mpr edge,
        (iso.symm z).property⟩
    · intro hy
      obtain ⟨neighbor, inside⟩ := Finset.mem_inter.mp hy
      let z : ↥S := ⟨y,inside⟩
      have edge : (T.induce (S : Set F)).Adj x z := (T.mem_neighborFinset v y).mp neighbor
      refine Finset.mem_map.mpr ⟨iso z, (cycleGraph (j+3)).mem_neighborFinset _ _ |>.mpr
        ((SimpleGraph.Iso.map_adj_iff iso).mpr edge), ?_⟩
      exact congrArg Subtype.val (RelIso.symm_apply_apply iso z)
  rw [← eq, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  exact cycleGraph_degree_three_le

theorem unique_outside [Fintype F] {T : SimpleGraph F} {minimum : ℕ} {S : Finset F}
    (deg : ∀ a, T.degree a ≤ 3) (cycle : LongCycle T minimum S)
    {v a b : F} (hv : v ∈ S) (aOut : a ∉ S) (bOut : b ∉ S)
    (va : T.Adj v a) (vb : T.Adj v b) : a = b := by
  by_contra different
  let N := T.neighborFinset v
  have sub : ({a,b} : Finset F) ⊆ N \ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with eq | hw
    · rw [eq]
      exact Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset v a).mpr va,aOut⟩
    · rw [Finset.mem_singleton.mp hw]
      exact Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset v b).mpr vb,bOut⟩
  have two : 2 ≤ (N \ S).card := (Finset.card_pair different).symm.le.trans (Finset.card_le_card sub)
  have inner : (N ∩ S).card = 2 := two_inside cycle v hv
  have cap : N.card ≤ 3 := deg v
  have split := Finset.card_inter_add_card_sdiff N S
  omega

/-- A maximal finite packing covers all long induced cycles in the sense
that none is wholly contained in the uncovered set. -/
theorem maximal_family [Fintype F] (T : SimpleGraph F) (minimum : ℕ) :
    ∃ family : Finset (Finset F), (family : Set (Finset F)).PairwiseDisjoint id ∧
      (∀ S ∈ family, LongCycle T minimum S) ∧
      ∀ S ⊆ Finset.univ \ family.biUnion id, ¬ LongCycle T minimum S := by
  let good (family : Finset (Finset F)) :=
    (family : Set (Finset F)).PairwiseDisjoint id ∧ ∀ S ∈ family, LongCycle T minimum S
  let valid := (Finset.univ : Finset (Finset F)).powerset.filter good
  have emp : ∅ ∈ valid := by simp [valid, good, Set.PairwiseDisjoint, Set.Pairwise]
  obtain ⟨family,hf,maximal⟩ := Finset.exists_max_image valid Finset.card ⟨∅,emp⟩
  obtain ⟨apart,cycles⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨family,apart,cycles,fun S subset cycle => ?_⟩
  have sep (U : Finset F) (hU : U ∈ family) : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact (Finset.mem_sdiff.mp (subset hx)).2 (Finset.mem_biUnion.mpr ⟨U,hU,hu⟩)
  have new : S ∉ family := by
    intro old
    obtain ⟨v,hv⟩ := nonempty_of_cycle cycle
    exact Finset.disjoint_left.mp (sep S old) hv hv
  have addValid : insert S family ∈ valid := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp, ?_, ?_⟩
    · intro X hX Y hY ne
      change X ∈ insert S family at hX
      change Y ∈ insert S family at hY
      rcases Finset.mem_insert.mp hX with hx | hx <;> rcases Finset.mem_insert.mp hY with hy | hy
      · exact (ne (hx.trans hy.symm)).elim
      · subst X
        exact sep _ hy
      · subst Y
        exact (sep _ hx).symm
      · exact apart hx hy ne
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact cycle
      · exact cycles _ hX
  have count := maximal (insert S family) addValid
  rw [Finset.card_insert_of_notMem new] at count
  omega

set_option maxHeartbeats 650000 in
/-- Order the chosen cycles after the remaining induced-cycle-free core.
Every nonzero level is a long induced cycle, with at most one neighbor
per vertex in the union of earlier levels. -/
theorem ordered [Fintype F] (T : SimpleGraph F) (degree : ∀ v, T.degree v ≤ 3) (minimum : ℕ) :
    ∃ (last : ℕ) (height : F → ℕ),
      (∀ a, height a ≤ last) ∧
      (∀ j < last, LongCycle T minimum (SteinerCyclePlacement.level height (j+1))) ∧
      (∀ S ⊆ SteinerCyclePlacement.through height 0, ¬ LongCycle T minimum S) ∧
      ∀ j < last, ∀ a ∈ SteinerCyclePlacement.level height (j+1),
        ∀ b ∈ SteinerCyclePlacement.through height j,
        ∀ c ∈ SteinerCyclePlacement.through height j, T.Adj a b → T.Adj a c → b = c := by
  obtain ⟨family, apart, cycles, maximal⟩ := maximal_family T minimum
  let ord : ↥family ≃ Fin family.card :=
    (Fintype.equivFin ↥family).trans (finCongr (Fintype.card_coe family))
  let height (v : F) := if has : ∃ S : ↥family, v ∈ S.val then (ord has.choose).val + 1 else 0
  have heightOf {v : F} (S : ↥family) (hv : v ∈ S.val) : height v = (ord S).val+1 := by
    have has : ∃ U : ↥family, v ∈ U.val := ⟨S,hv⟩
    have same : has.choose = S := by
      apply Subtype.ext
      by_contra diff
      exact Finset.disjoint_left.mp (apart has.choose.property S.property diff) has.choose_spec hv
    simp only [height, dif_pos has, same]
  have first : SteinerCyclePlacement.through height 0 = Finset.univ \ family.biUnion id := by
    ext v
    rw [SteinerCyclePlacement.mem_prefix, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Nat.le_zero]
    by_cases has : ∃ S : ↥family, v ∈ S.val
    · obtain ⟨S,hS⟩ := has
      rw [heightOf S hS]
      simp only [Nat.add_one_ne_zero, false_iff, not_not]
      exact Finset.mem_biUnion.mpr ⟨S.val,S.property,hS⟩
    · rw [show height v = 0 by simp only [height, dif_neg has]]
      simp only [true_iff]
      intro mem
      obtain ⟨S,hS,hv⟩ := Finset.mem_biUnion.mp mem
      exact has ⟨⟨S,hS⟩,hv⟩
  have indexed (j : Fin family.card) :
      SteinerCyclePlacement.level height (j.val+1) = (ord.symm j).val := by
    ext v
    rw [SteinerCyclePlacement.mem_level]
    constructor
    · intro hv
      by_cases has : ∃ S : ↥family, v ∈ S.val
      · rw [heightOf has.choose has.choose_spec] at hv
        have eq : ord has.choose = j := Fin.ext (by omega)
        have eqS : has.choose = ord.symm j := ord.injective (eq.trans (ord.apply_symm_apply j).symm)
        exact eqS ▸ has.choose_spec
      · rw [show height v = 0 by simp only [height, dif_neg has]] at hv
        omega
    · intro hv
      rw [heightOf (ord.symm j) hv, ord.apply_symm_apply]
  have every (j : ℕ) (hj : j < family.card) :
      LongCycle T minimum (SteinerCyclePlacement.level height (j+1)) := by
    let i : Fin family.card := ⟨j,hj⟩
    rw [indexed i]
    exact cycles _ (ord.symm i).property
  refine ⟨family.card, height, ?_, every, ?_, ?_⟩
  · intro a
    by_cases has : ∃ S : ↥family, a ∈ S.val
    · rw [heightOf has.choose has.choose_spec]
      exact (ord has.choose).isLt
    · rw [show height a = 0 by simp only [height, dif_neg has]]
      exact Nat.zero_le _
  · rw [first]
    exact maximal
  · intro j hj a ha b hb c hc e1 e2
    have external (v : F) (hv : v ∈ SteinerCyclePlacement.through height j) :
        v ∉ SteinerCyclePlacement.level height (j+1) := by
      intro bad
      have hu := SteinerCyclePlacement.mem_prefix.mp hv
      have hbad := SteinerCyclePlacement.mem_level.mp bad
      omega
    exact unique_outside degree (every j hj) ha (external b hb) (external c hc) e1 e2

set_option maxHeartbeats 650000 in
/-- It suffices to embed the core without long induced cycles and one
cycle at a time in the prescribed candidate sets. The order and labels
for the whole subcubic graph are chosen by the checked finite arguments. -/
theorem from_core_and_cycles {V : Type*} [Fintype F] [Fintype V]
    (T : SimpleGraph F) (R : SimpleGraph V) (degree : ∀ a, T.degree a ≤ 3) (minimum : ℕ)
    (cells : Bool × Fin 10 → Finset V) (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    {p K α : ℝ} (hp : 0 < p) (hK : 0 < K) (A : Finset (Sym2 V))
    (good : SteinerReserveGraph.Good p K α A)
    (sub : R ≤ fromEdgeSet (A : Set (Sym2 V)))
    (m want full charge : ℕ) (smallTarget : Fintype.card F ≤ m) (room : m ≤ Fintype.card V)
    (linear : α * (Fintype.card V : ℝ) ≤ m)
    (cutGap : 4*p*m < (charge : ℝ)) (chargeFit : charge ≤ full - want)
    (spare : want + 3 * (⌈K/p⌉₊ - 1) ≤ full)
    (ordinary : ∀ c, want + m ≤ (cells (false,c)).card)
    (cycleLinks : ∀ i, ∀ x ∈ cells i, ∀ j, i.2 ≠ j.2 →
      full ≤ (SteinerRegularTrimming.links R x (cells j)).card)
    (core : ∀ S : Finset F, (∀ U ⊆ S, ¬ LongCycle T minimum U) →
      ∃ f : F → V, SteinerCycleEmbedding.ValidOn T R f S ∧
        (∀ x ∈ S, ∀ i, f x ∉ cells i) ∧
        ∀ x ∈ S, ∀ i, full ≤ (SteinerRegularTrimming.links R (f x) (cells i)).card)
    (cycle : ∀ (initial P Q : Finset F) (label : F → Fin 10),
      (∀ ⦃v w⦄, v ≠ w → (T.Adj v w ∨ ∃ u, T.Adj v u ∧ T.Adj u w) → label v ≠ label w) →
      LongCycle T minimum Q → Disjoint P Q →
      (∀ a ∈ Q, ∀ b ∈ P, ∀ c ∈ P, T.Adj a b → T.Adj a c → b = c) →
      ∀ state : SteinerCyclePlacement.Prefix T R initial P label cells charge,
        SteinerCyclePlacement.CanEmbed T R P Q state.place label cells want) :
    T.IsContained R := by
  obtain ⟨last,height,ends,cycles,remaining,parents⟩ := ordered T degree minimum
  obtain ⟨label, different⟩ := SteinerCycleColors.ten T degree
  obtain ⟨start,valid,outside,startLinks⟩ := core (SteinerCyclePlacement.through height 0) remaining
  obtain ⟨f, copy, _⟩ := SteinerCyclePlacement.embed_levels T R degree height last ends label
    (fun {_ _} e => different (T.ne_of_adj e) (Or.inl e)) cells apart start valid outside
    hp hK A good sub m want full charge smallTarget room linear cutGap chargeFit spare ordinary
    startLinks cycleLinks parents (fun j hj state =>
      cycle (SteinerCyclePlacement.through height 0) (SteinerCyclePlacement.through height j)
        (SteinerCyclePlacement.level height (j+1)) label different (cycles j hj)
        (SteinerCyclePlacement.disjoint_next height j) (parents j hj) state)
  exact SteinerCycleEmbedding.contained_of_valid T R f copy

end SteinerCycleDecomposition
