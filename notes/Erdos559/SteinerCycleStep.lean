import notes.Erdos559.SteinerCyclePlacement

/-!
# One step of the cycle placement

The only within-block input is a copy in any adequately sized collection
of free candidate sets. The extension records exactly which bank was used
and preserves the cut witnesses needed to bound future reserve use.
-/

open Finset SimpleGraph SteinerCycleEmbedding SteinerRegularTrimming
open scoped Classical

namespace SteinerCyclePlacement

variable {F V C : Type*} {T : SimpleGraph F} {G : SimpleGraph V} {initial P : Finset F}
  {label : F → C} {cells : Bool × C → Finset V} {charge : ℕ}

/-- The within-block embedding condition after a bank has supplied enough
unoccupied candidates for each vertex of the next block. -/
def CanEmbed (T : SimpleGraph F) (G : SimpleGraph V) (P next : Finset F)
    (placed : F → V) (label : F → C) (cells : Bool × C → Finset V) (want : ℕ) : Prop :=
  ∀ side : F → Bool,
    (∀ a ∈ next, want ≤ ((candidates T G P placed a (cells (side a,label a))) \ P.image placed).card) →
    ∃ g : F → V, ValidOn T G g next ∧ ∀ a ∈ next,
      g a ∈ candidates T G P placed a (cells (side a,label a)) \ P.image placed

set_option maxHeartbeats 900000 in
theorem step (state : Prefix T G initial P label cells charge) (next : Finset F)
    (apart : Disjoint P next) (initialIn : initial ⊆ P)
    (disjointCells : Pairwise fun i j => Disjoint (cells i) (cells j))
    {want full bound : ℕ} (spare : want + bound ≤ full) (load : charge ≤ full - want)
    (reserve : (occupied P initial state.place state.bank true).card ≤ bound)
    (oneParent : ∀ a ∈ next, ∀ b ∈ P, ∀ c ∈ P, T.Adj a b → T.Adj a c → b = c)
    (roomUnattached : ∀ a ∈ next, want + P.card ≤ (cells (false,label a)).card)
    (roomAttached : ∀ a ∈ next, ∀ b ∈ P, T.Adj a b → ∀ side,
      full ≤ (links G (state.place b) (cells (side,label a))).card)
    (embed : CanEmbed T G P next state.place label cells want) :
    ∃ result : Prefix T G initial (P ∪ next) label cells charge,
      ∀ a ∈ P, result.place a = state.place a := by
  let used (b : Bool) := occupied P initial state.place state.bank b
  let pool (a : F) (b : Bool) := candidates T G P state.place a (cells (b,label a))
  let free (a : F) (b : Bool) := pool a b \ used b
  let chooseBank (a : F) : Bool := if (free a false).card < want then true else false
  have inside (a : F) (b : Bool) : pool a b ⊆ cells (b,label a) :=
    fun _ h => (mem_candidates.mp h).1
  have freeEq (a : F) (b : Bool) : free a b = pool a b \ P.image state.place :=
    free_in_cell state disjointCells (i := (b,label a)) (inside a b)
  have anchor (a : F) (ha : a ∈ next) (short : (free a false).card < want) :
      ∃ u ∈ P, T.Adj a u := by
    by_contra absent
    have noNeighbor : ∀ u ∈ P, ¬ T.Adj a u := fun u hu e => absent ⟨u,hu,e⟩
    have first : pool a false = cells (false,label a) :=
      candidates_unattached T G P state.place a _ noNeighbor
    have countUsed : (used false).card ≤ P.card :=
      (Finset.card_le_card (occupied_subset_image P initial state.place state.bank false)).trans
        Finset.card_image_le
    obtain ⟨S, sub, card⟩ := SteinerCycleReserve.reserve_available (cells (false,label a))
      (used false) (roomUnattached a ha) countUsed
    have fit : S ⊆ free a false := by simpa only [free, first] using sub
    exact (not_lt_of_ge (card ▸ Finset.card_le_card fit)) short
  have anchoredPool (a : F) (ha : a ∈ next) {u : F} (hu : u ∈ P) (edge : T.Adj a u) (b : Bool) :
      pool a b = links G (state.place u) (cells (b,label a)) :=
    candidates_attached T G P state.place a u _ hu edge
      (fun v hv e => oneParent a ha v hv u hu e edge)
  have enough (a : F) (ha : a ∈ next) : want ≤ (free a (chooseBank a)).card := by
    by_cases short : (free a false).card < want
    · obtain ⟨u,hu,e⟩ := anchor a ha short
      have fullPool : full ≤ (pool a true).card := by
        rw [anchoredPool a ha hu e]
        exact roomAttached a ha u hu e true
      obtain ⟨S, sub, card⟩ := SteinerCycleReserve.reserve_available (pool a true) (used true)
        (spare.trans fullPool) reserve
      have enough : want ≤ (free a true).card := card ▸ Finset.card_le_card sub
      simpa only [chooseBank, if_pos short] using enough
    · simpa only [chooseBank, if_neg short] using le_of_not_gt short
  have ready (a : F) (ha : a ∈ next) :
      want ≤ (pool a (chooseBank a) \ P.image state.place).card := by
    rw [← freeEq a (chooseBank a)]
    exact enough a ha
  obtain ⟨g, copy, picked⟩ := embed chooseBank ready
  obtain ⟨h, valid, was, becomes⟩ := extend T G P next apart state.place g state.valid copy
    (fun a => cells (chooseBank a,label a)) picked
  let bank (a : F) := if a ∈ next then chooseBank a else state.bank a
  have keepBank (a : F) (ha : a ∈ P) : bank a = state.bank a :=
    if_neg (fun hn => Finset.disjoint_left.mp apart ha hn)
  have newBank (a : F) (ha : a ∈ next) : bank a = chooseBank a := if_pos ha
  have inBoth : P ⊆ P ∪ next := Finset.subset_union_left
  have monotoneUsed : used false ⊆ occupied (P ∪ next) initial h bank false :=
    occupied_mono inBoth was keepBank
  refine ⟨⟨h, bank, valid, ?_, ?_, ?_⟩, was⟩
  · intro a _ hi
    have old := initialIn hi
    rw [was a old]
    exact state.outside a old hi
  · intro a ha
    obtain ⟨current, ni⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp current with old | new
    · rw [was a old, keepBank a old]
      exact state.located a (Finset.mem_sdiff.mpr ⟨old,ni⟩)
    · rw [becomes a new, newBank a new]
      exact inside a (chooseBank a) (Finset.mem_sdiff.mp (picked a new)).1
  · intro a ha hbank
    obtain ⟨current, ni⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp current with old | new
    · rw [keepBank a old] at hbank
      obtain ⟨u,hu,e,oldCharge⟩ := state.charged a (Finset.mem_sdiff.mpr ⟨old,ni⟩) hbank
      refine ⟨u, inBoth hu, e, ?_⟩
      rw [was u hu]
      exact oldCharge.trans (Finset.card_le_card (links_mono G _ monotoneUsed))
    · have short : (free a false).card < want := by
        by_contra nope
        rw [newBank a new] at hbank
        simp only [chooseBank, if_neg nope, Bool.false_eq_true] at hbank
      obtain ⟨u,hu,e⟩ := anchor a new short
      have fullPool : full ≤ (pool a false).card := by
        rw [anchoredPool a new hu e]
        exact roomAttached a new u hu e false
      have linksFrom : ∀ x ∈ pool a false, G.Adj (state.place u) x :=
        fun _ hx => (mem_candidates.mp hx).2 u hu e
      have overflow := SteinerCycleReserve.primary_overload G (state.place u) (pool a false)
        (used false) (show want ≤ full by omega) linksFrom fullPool short
      refine ⟨u, inBoth hu, e.symm, ?_⟩
      rw [was u hu]
      exact (load.trans overflow.le).trans (Finset.card_le_card (links_mono G _ monotoneUsed))

end SteinerCyclePlacement
