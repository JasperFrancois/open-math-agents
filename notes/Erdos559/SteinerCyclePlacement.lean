import notes.Erdos559.SteinerCycleEmbedding
import notes.Erdos559.SteinerReserveGraph

/-!
# Occupancy and anchor charges for a partial cycle embedding

The first bank receives a vertex whenever it has enough unoccupied
candidates. Every vertex placed in the reserve bank charges a neighbor
that was already placed. A charge certifies that sufficiently many
neighbors of that anchor are occupied in the first bank.
-/

open Finset SimpleGraph SteinerCycleEmbedding SteinerRegularTrimming
open scoped Classical

namespace SteinerCyclePlacement

variable {F V C : Type*}

noncomputable def occupied (P initial : Finset F) (f : F → V) (bank : F → Bool) (b : Bool) : Finset V :=
  ((P \ initial).filter fun x => bank x = b).image f

structure Prefix (T : SimpleGraph F) (G : SimpleGraph V) (initial P : Finset F)
    (label : F → C) (cells : Bool × C → Finset V) (charge : ℕ) where
  place : F → V
  bank : F → Bool
  valid : ValidOn T G place P
  outside : ∀ x ∈ P, x ∈ initial → ∀ i, place x ∉ cells i
  located : ∀ x ∈ P \ initial, place x ∈ cells (bank x, label x)
  charged : ∀ x ∈ P \ initial, bank x = true → ∃ a ∈ P, T.Adj a x ∧
    charge ≤ (links G (place a) (occupied P initial place bank false)).card

variable {T : SimpleGraph F} {G : SimpleGraph V} {initial P : Finset F}
  {label : F → C} {cells : Bool × C → Finset V} {charge : ℕ}

theorem occupied_subset_image (P initial : Finset F) (f : F → V) (bank : F → Bool) (b : Bool) :
    occupied P initial f bank b ⊆ P.image f := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem f (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1

theorem occupied_mono {P Q initial : Finset F} {f g : F → V} {bank bank' : F → Bool} {b : Bool}
    (sub : P ⊆ Q) (mapEq : ∀ x ∈ P, g x = f x) (bankEq : ∀ x ∈ P, bank' x = bank x) :
    occupied P initial f bank b ⊆ occupied Q initial g bank' b := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hx
  obtain ⟨inP, ni⟩ := Finset.mem_sdiff.mp hp
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨sub inP,ni⟩, (bankEq x inP).trans ht⟩, mapEq x inP⟩

theorem occupied_in_cell (state : Prefix T G initial P label cells charge)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    {i : Bool × C} {v : V} (hv : v ∈ cells i) (used : v ∈ P.image state.place) :
    v ∈ occupied P initial state.place state.bank i.1 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp used
  have notInitial : x ∉ initial := fun hi => state.outside x hx hi i hv
  have internal := Finset.mem_sdiff.mpr ⟨hx,notInitial⟩
  have eq : (state.bank x, label x) = i := by
    by_contra bad
    exact Finset.disjoint_left.mp (apart bad) (state.located x internal) hv
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨internal,congrArg Prod.fst eq⟩)

theorem free_in_cell (state : Prefix T G initial P label cells charge)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    {i : Bool × C} {pool : Finset V} (sub : pool ⊆ cells i) :
    pool \ occupied P initial state.place state.bank i.1 = pool \ P.image state.place := by
  ext v
  constructor
  · intro h
    obtain ⟨inside, free⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨inside,fun used => free (occupied_in_cell state apart (sub inside) used)⟩
  · intro h
    obtain ⟨inside, free⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨inside,fun used => free (occupied_subset_image P initial _ _ _ used)⟩

/-- At most three placements can charge a given anchor. Therefore the
upper bound on cuts into the occupied first bank also bounds reserve use. -/
theorem reserve_use [Fintype F] (state : Prefix T G initial P label cells charge)
    (degree : ∀ x, T.degree x ≤ 3) {maxAnchors : ℕ} (ht : 0 < maxAnchors)
    {cap : ℝ} (strict : cap < charge)
    (cut : ∀ U : Finset V, maxAnchors ≤ U.card →
      ((G.interedges U (occupied P initial state.place state.bank false)).card : ℝ) ≤ cap * U.card) :
    (occupied P initial state.place state.bank true).card ≤ 3 * (maxAnchors - 1) := by
  let fallback := (P \ initial).filter fun x => state.bank x = true
  let first := occupied P initial state.place state.bank false
  have pick (x : F) : ∃ a : F, x ∈ fallback → a ∈ P ∧ T.Adj a x ∧
      charge ≤ (links G (state.place a) first).card := by
    by_cases hx : x ∈ fallback
    · obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hx
      obtain ⟨a,ha,e,charge⟩ := state.charged x hi hb
      exact ⟨a,fun _ => ⟨ha,e,charge⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose parent witness using pick
  have within : fallback.image parent ⊆ P := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (witness y hy).1
  have uses := anchor_fiber T degree state.place parent fallback
    (fun _ hx _ hy => state.valid.1 (within hx) (within hy)) (fun x hx => (witness x hx).2.1)
  have cutBound := SteinerCycleReserve.fallback_bound G first fallback (state.place ∘ parent)
    maxAnchors 3 ht strict cut
    (fun x hx => by exact_mod_cast (witness x hx).2.2) uses
  exact (Finset.card_image_le : (fallback.image state.place).card ≤ fallback.card).trans cutBound.2

end SteinerCyclePlacement
