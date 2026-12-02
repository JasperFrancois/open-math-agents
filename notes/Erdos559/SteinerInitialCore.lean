import notes.Erdos559.SteinerCycleDecomposition

/-!
# Keep the initial core in the larger monochromatic host

The sparse graph is used for edges incident to the later cycle blocks.
The initial core may already have been embedded in a larger monochromatic
graph. Delete its internal edges from the target while running the
sparse embedding, then restore exactly those edges using the prescribed
core copy.
-/

open Finset SimpleGraph SteinerCycleEmbedding
open scoped Classical

namespace SteinerInitialCore

variable {F V C : Type*}

def withoutCore (T : SimpleGraph F) (initial : Finset F) : SimpleGraph F where
  Adj a b := T.Adj a b ∧ ¬ (a ∈ initial ∧ b ∈ initial)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun h' => h.2 ⟨h'.2,h'.1⟩⟩⟩
  loopless := ⟨fun x h => T.loopless.irrefl x h.1⟩

theorem withoutCore_le (T : SimpleGraph F) (initial : Finset F) :
    withoutCore T initial ≤ T :=
  fun {_ _} e => e.1

theorem adj_iff_not_core {T : SimpleGraph F} {initial : Finset F} {a b : F}
    (outside : a ∉ initial ∨ b ∉ initial) :
    (withoutCore T initial).Adj a b ↔ T.Adj a b :=
  ⟨And.left, fun e => ⟨e,fun h => outside.elim (fun h' => h' h.1) (fun h' => h' h.2)⟩⟩

theorem withoutCore_degree [Fintype F] (T : SimpleGraph F) (initial : Finset F) (a : F) :
    (withoutCore T initial).degree a ≤ T.degree a := by
  apply Finset.card_le_card
  intro b hb
  exact (T.mem_neighborFinset a b).mpr (((withoutCore T initial).mem_neighborFinset a b).mp hb).1

theorem induce_outside_core {T : SimpleGraph F} {initial block : Finset F}
    (disj : Disjoint initial block) :
    (withoutCore T initial).induce (block : Set F) = T.induce (block : Set F) := by
  ext a b
  exact adj_iff_not_core (.inl (fun h => Finset.disjoint_left.mp disj h a.property))

theorem longCycle_outside_core {T : SimpleGraph F} {initial block : Finset F} {minimum : ℕ}
    (disj : Disjoint initial block) (cycle : SteinerCycleDecomposition.LongCycle T minimum block) :
    SteinerCycleDecomposition.LongCycle (withoutCore T initial) minimum block := by
  simpa only [SteinerCycleDecomposition.LongCycle, induce_outside_core disj] using cycle

theorem candidates_outside_core {T : SimpleGraph F} {R : SimpleGraph V}
    {initial : Finset F} (old : Finset F) (placed : F → V) (a : F) (pool : Finset V)
    (outside : a ∉ initial) :
    candidates (withoutCore T initial) R old placed a pool = candidates T R old placed a pool := by
  ext x
  simp only [mem_candidates]
  constructor
  · rintro ⟨inside,edge⟩
    exact ⟨inside,fun b hb e => edge b hb ((adj_iff_not_core (.inl outside)).mpr e)⟩
  · rintro ⟨inside,edge⟩
    exact ⟨inside,fun b hb e => edge b hb e.1⟩

/-- After removing the internal core edges, injectivity is the only
graph-embedding condition on the prescribed initial placement. -/
theorem valid_initial {T : SimpleGraph F} {R : SimpleGraph V} {initial : Finset F}
    {start : F → V} (inj : Set.InjOn start (initial : Set F)) :
    ValidOn (withoutCore T initial) R start initial := by
  refine ⟨inj,?_⟩
  intro a ha b hb e
  exact (e.2 ⟨ha,hb⟩).elim

/-- Any sparse copy agreeing with the initial placement becomes a copy
of the original target in the larger host. -/
theorem restore_core [Fintype F] {T : SimpleGraph F} {R H : SimpleGraph V}
    (sub : R ≤ H) (initial : Finset F) (start f : F → V)
    (core : ValidOn T H start initial)
    (sparse : ValidOn (withoutCore T initial) R f Finset.univ)
    (agree : ∀ a ∈ initial, f a = start a) :
    ValidOn T H f Finset.univ := by
  refine ⟨sparse.1,?_⟩
  intro a ha b hb edge
  by_cases both : a ∈ initial ∧ b ∈ initial
  · rw [agree a both.1,agree b both.2]
    exact core.2 a both.1 b both.2 edge
  · exact sub (sparse.2 a ha b hb ⟨edge,both⟩)

set_option maxHeartbeats 850000 in
/-- Preserve the prescribed core copy in the larger host while the
sparse graph supplies every edge of the cycle placement. -/
theorem embed_levels_with_core [Fintype F] [Fintype V] (T : SimpleGraph F) (R H : SimpleGraph V)
    (larger : R ≤ H)
    (degree : ∀ a, T.degree a ≤ 3) (height : F → ℕ) (last : ℕ)
    (ends : ∀ a, height a ≤ last) (label : F → C)
    (proper : ∀ ⦃a b⦄, T.Adj a b → label a ≠ label b)
    (cells : Bool × C → Finset V) (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (start : F → V) (validStart : ValidOn T H start (SteinerCyclePlacement.through height 0))
    (outside : ∀ a ∈ SteinerCyclePlacement.through height 0, ∀ i, start a ∉ cells i)
    {p K α : ℝ} (hp : 0 < p) (hK : 0 < K) (A : Finset (Sym2 V))
    (good : SteinerReserveGraph.Good p K α A)
    (sub : R ≤ fromEdgeSet (A : Set (Sym2 V)))
    (m want full charge : ℕ) (smallTarget : Fintype.card F ≤ m) (room : m ≤ Fintype.card V)
    (linear : α * (Fintype.card V : ℝ) ≤ m)
    (cutGap : 4*p*m < (charge : ℝ)) (chargeFit : charge ≤ full - want)
    (spare : want + 3 * (⌈K/p⌉₊ - 1) ≤ full)
    (ordinary : ∀ c, want + m ≤ (cells (false,c)).card)
    (startLinks : ∀ a ∈ SteinerCyclePlacement.through height 0, ∀ i,
      full ≤ (SteinerRegularTrimming.links R (start a) (cells i)).card)
    (cycleLinks : ∀ i, ∀ x ∈ cells i, ∀ j, i.2 ≠ j.2 →
      full ≤ (SteinerRegularTrimming.links R x (cells j)).card)
    (oneParent : ∀ j < last, ∀ a ∈ SteinerCyclePlacement.level height (j+1),
      ∀ b ∈ SteinerCyclePlacement.through height j, ∀ c ∈ SteinerCyclePlacement.through height j,
        T.Adj a b → T.Adj a c → b = c)
    (embed : ∀ j < last, ∀ state : SteinerCyclePlacement.Prefix
      (withoutCore T (SteinerCyclePlacement.through height 0)) R
      (SteinerCyclePlacement.through height 0) (SteinerCyclePlacement.through height j) label cells charge,
      SteinerCyclePlacement.CanEmbed (withoutCore T (SteinerCyclePlacement.through height 0)) R
        (SteinerCyclePlacement.through height j) (SteinerCyclePlacement.level height (j+1))
        state.place label cells want) :
    ∃ f : F → V, ValidOn T H f Finset.univ ∧
      ∀ a ∈ SteinerCyclePlacement.through height 0, f a = start a := by
  let initial := SteinerCyclePlacement.through height 0
  let sparse := withoutCore T initial
  obtain ⟨f,valid,agree⟩ := SteinerCyclePlacement.embed_levels sparse R
    (fun a => (withoutCore_degree T initial a).trans (degree a))
    height last ends label (fun {_ _} e => proper e.1) cells apart start
    (valid_initial validStart.1) outside hp hK A good sub m want full charge smallTarget room linear
    cutGap chargeFit spare ordinary startLinks cycleLinks
    (fun j hj a ha b hb c hc e₁ e₂ => oneParent j hj a ha b hb c hc e₁.1 e₂.1) embed
  exact ⟨f,restore_core larger initial start f validStart valid agree,agree⟩

end SteinerInitialCore
