import notes.Erdos559.SteinerCycleStep

/-!
# Embedding a cycle partition from a single-block embedding condition

Theorem 3.11 in Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three* (https://arxiv.org/abs/2207.05048), embeds the
partition sequentially. This proves that iteration assuming the
within-cycle copy theorem. The bound on reserve use comes from a uniform
cut event in the independently sampled graph.
-/

open Finset SimpleGraph SteinerCycleEmbedding SteinerRegularTrimming
open scoped Classical

namespace SteinerCyclePlacement

variable {F V C : Type*}

noncomputable def through [Fintype F] (height : F → ℕ) (j : ℕ) : Finset F :=
  Finset.univ.filter fun a => height a ≤ j

noncomputable def level [Fintype F] (height : F → ℕ) (j : ℕ) : Finset F :=
  Finset.univ.filter fun a => height a = j

theorem mem_prefix [Fintype F] {height : F → ℕ} {a : F} {j : ℕ} :
    a ∈ through height j ↔ height a ≤ j := by simp [through]

theorem mem_level [Fintype F] {height : F → ℕ} {a : F} {j : ℕ} :
    a ∈ level height j ↔ height a = j := by simp [level]

theorem prefix_mono [Fintype F] (height : F → ℕ) {j k : ℕ} (hj : j ≤ k) :
    through height j ⊆ through height k :=
  fun _ ha => mem_prefix.mpr ((mem_prefix.mp ha).trans hj)

theorem disjoint_next [Fintype F] (height : F → ℕ) (j : ℕ) :
    Disjoint (through height j) (level height (j+1)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have before := mem_prefix.mp ha
  have later := mem_level.mp hb
  omega

theorem prefix_succ [Fintype F] (height : F → ℕ) (j : ℕ) :
    through height j ∪ level height (j+1) = through height (j+1) := by
  ext a
  simp only [Finset.mem_union, mem_prefix, mem_level]
  omega

set_option maxHeartbeats 850000 in
/-- Preserve the prescribed copy of the initial region and embed every
remaining block in the twenty-cell host. The within-block condition is
the only embedding input beyond the initial region. -/
theorem embed_levels [Fintype F] [Fintype V] (T : SimpleGraph F) (R : SimpleGraph V)
    (degree : ∀ a, T.degree a ≤ 3) (height : F → ℕ) (last : ℕ)
    (ends : ∀ a, height a ≤ last) (label : F → C)
    (proper : ∀ ⦃a b⦄, T.Adj a b → label a ≠ label b)
    (cells : Bool × C → Finset V) (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (start : F → V) (validStart : ValidOn T R start (through height 0))
    (outside : ∀ a ∈ through height 0, ∀ i, start a ∉ cells i)
    {p K α : ℝ} (hp : 0 < p) (hK : 0 < K) (A : Finset (Sym2 V))
    (good : SteinerReserveGraph.Good p K α A)
    (sub : R ≤ fromEdgeSet (A : Set (Sym2 V)))
    (m want full charge : ℕ) (smallTarget : Fintype.card F ≤ m) (room : m ≤ Fintype.card V)
    (linear : α * (Fintype.card V : ℝ) ≤ m)
    (cutGap : 4*p*m < (charge : ℝ)) (chargeFit : charge ≤ full - want)
    (spare : want + 3 * (⌈K/p⌉₊ - 1) ≤ full)
    (ordinary : ∀ c, want + m ≤ (cells (false,c)).card)
    (startLinks : ∀ a ∈ through height 0, ∀ i, full ≤ (links R (start a) (cells i)).card)
    (cycleLinks : ∀ i, ∀ x ∈ cells i, ∀ j, i.2 ≠ j.2 → full ≤ (links R x (cells j)).card)
    (oneParent : ∀ j < last, ∀ a ∈ level height (j+1), ∀ b ∈ through height j,
      ∀ c ∈ through height j, T.Adj a b → T.Adj a c → b = c)
    (embed : ∀ j < last, ∀ state : Prefix T R (through height 0) (through height j) label cells charge,
      CanEmbed T R (through height j) (level height (j+1)) state.place label cells want) :
    ∃ f : F → V, ValidOn T R f Finset.univ ∧
      ∀ a ∈ through height 0, f a = start a := by
  let initial := through height 0
  have reached : ∀ j ≤ last, ∃ state : Prefix T R initial (through height j) label cells charge,
      ∀ a ∈ initial, state.place a = start a := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨start, fun _ => false, validStart, fun a _ ha => outside a ha, ?_, ?_⟩, fun _ _ => rfl⟩
      · intro a ha
        change a ∈ initial \ initial at ha
        simp at ha
      · intro a ha
        change a ∈ initial \ initial at ha
        simp at ha
    | succ j ih =>
      intro bound
      have jlt : j < last := by omega
      obtain ⟨state, agree⟩ := ih jlt.le
      let P := through height j
      let Q := level height (j+1)
      have initialIn : initial ⊆ P := prefix_mono height (Nat.zero_le j)
      have pSize : P.card ≤ m := (Finset.card_le_univ P).trans smallTarget
      have usedSize : (occupied P initial state.place state.bank false).card ≤ m :=
        ((Finset.card_le_card (occupied_subset_image P initial _ _ _)).trans Finset.card_image_le).trans pSize
      have firstCut := SteinerReserveGraph.padded_cut hp A good R sub
        (occupied P initial state.place state.bank false) usedSize room linear
      have use := reserve_use state degree (Nat.ceil_pos.mpr (div_pos hK hp)) cutGap firstCut
      have anchored (a : F) (_ : a ∈ Q) (b : F) (hb : b ∈ P) (edge : T.Adj a b) (s : Bool) :
          full ≤ (links R (state.place b) (cells (s,label a))).card := by
        by_cases initialB : b ∈ initial
        · rw [agree b initialB]
          exact startLinks b initialB (s,label a)
        · exact cycleLinks (state.bank b,label b) (state.place b)
            (state.located b (Finset.mem_sdiff.mpr ⟨hb,initialB⟩)) (s,label a) (proper edge.symm)
      obtain ⟨nextState, kept⟩ := step state Q (disjoint_next height j) initialIn apart
        spare chargeFit use (oneParent j jlt)
        (fun a _ => (Nat.add_le_add_left pSize want).trans (ordinary (label a)))
        anchored (embed j jlt state)
      have assembled : ∃ state' : Prefix T R initial (P ∪ Q) label cells charge,
          ∀ a ∈ initial, state'.place a = start a :=
        ⟨nextState, fun a ha => (kept a (initialIn ha)).trans (agree a ha)⟩
      rwa [show P ∪ Q = through height (j+1) from prefix_succ height j] at assembled
  obtain ⟨state, agree⟩ := reached last le_rfl
  have all : through height last = (Finset.univ : Finset F) := by
    ext a
    simp [mem_prefix, ends]
  refine ⟨state.place, ?_, agree⟩
  rw [← all]
  exact state.valid

end SteinerCyclePlacement
