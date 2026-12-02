import notes.Erdos559.SteinerGreedyPath
import notes.Erdos559.SteinerEmbeddingBudget

/-!
# An anchored sparse path embeds using the concentration event

A path predecessor is used only once, while an external anchor can be
used a bounded number of times. The bank state provides the exhausted
common neighborhoods and concentration bounds every bank's occupancy.
-/

open Finset SimpleGraph SteinerGreedyPath
open scoped Classical

namespace SteinerEmbeddingBanks

variable {V : Type*}

set_option maxHeartbeats 850000 in
theorem anchored_path [Fintype V] [Nonempty V] {t k : ℕ} (A : Finset (Sym2 V))
    (R : SimpleGraph V) (subgraph : R ≤ fromEdgeSet (A : Set (Sym2 V)))
    {p δ η : ℝ} (margin : 2*δ ≤ η) (good : SteinerCommonNeighborhoods.Uniform 2 p δ A)
    (pool : Fin t → Fin (k+1) → Finset V) (zones : Fin (k+1) → Finset V)
    (disjoint : Pairwise fun b c => Disjoint (zones b) (zones c))
    (included : ∀ i b, pool i b ⊆ zones b)
    (anchor : Fin t → V) (Δ : ℕ)
    (repetition : ∀ x : V, ((Finset.univ : Finset (Fin t)).filter fun i => anchor i = x).card ≤ Δ)
    (external : ∀ i j b, anchor i ∉ pool j b)
    (anchored : ∀ i b, ∀ x ∈ pool i b, R.Adj x (anchor i))
    (start : ∀ i : Fin t, i.val = 0 → (pool i 0).Nonempty)
    (positive : 0 < η*(Fintype.card V : ℝ)*p^2)
    (supply : ∀ i : Fin t, 0 < i.val → ∀ b c, ∀ x ∈ pool (predecessor i) c,
      η*(Fintype.card V : ℝ)*p^2 ≤ (neighbors R x (pool i b)).card)
    (limit : Fin (k+1) → ℝ)
    (base : (t : ℝ) < limit 0)
    (budget : ∀ b : Fin (k+1), 0 < b.val →
      2*((Δ+1 : ℕ) : ℝ)*limit (SteinerTreeJoin.previous b) ≤
        limit b*(η-2*δ)*Fintype.card V*p^2)
    (few : ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4)
    (last : limit (Fin.last k) ≤ 1) :
    ∃ (f : (pathGraph t).Copy R) (bank : Fin t → Fin (k+1)),
      ∀ i, f i ∈ pool i (bank i) := by
  have supplies (i : Fin t) (pos : 0 < i.val) (b c : Fin (k+1))
      (x : V) (hx : x ∈ pool (predecessor i) c) : (neighbors R x (pool i b)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast positive.trans_le (supply i pos b c x hx))
  apply contained_of_last_empty R pool zones disjoint included start supplies
  intro r _ s
  have bound0 : ((s.used 0).card : ℝ) < limit 0 := by
    have cardBound : (s.used 0).card ≤ Fintype.card (Fin t) :=
      Finset.card_image_le.trans (Finset.card_le_univ _)
    have le : (s.used 0).card ≤ t := cardBound.trans_eq (Fintype.card_fin _)
    exact (show ((s.used 0).card : ℝ) ≤ t by exact_mod_cast le).trans_lt base
  apply unused_of_one s.used limit _ last
  apply bank_bounds (I := Fin t) A margin good s.used limit (Δ+1) (by omega) bound0 budget few
  intro b posB
  let U := (prefixVertices t r).filter fun i => s.bank i = b
  let prev (i : Fin t) := s.place (predecessor i)
  let pair (i : Fin t) : Finset V := {anchor i,prev i}
  let pastCandidates (i : Fin t) := neighbors R (prev i) (pool i (SteinerTreeJoin.previous b))
  have inPrefix {i : Fin t} (hi : i ∈ U) : i ∈ prefixVertices t r := (Finset.mem_filter.mp hi).1
  have atBank {i : Fin t} (hi : i ∈ U) : s.bank i = b := (Finset.mem_filter.mp hi).2
  have posI {i : Fin t} (hi : i ∈ U) : 0 < i.val := by
    by_contra! h
    have zero := s.firstBank i (inPrefix hi) (by omega)
    have impossible : b.val = 0 := congrArg Fin.val ((atBank hi).symm.trans zero)
    omega
  have inPrev {i : Fin t} (hi : i ∈ U) : predecessor i ∈ prefixVertices t r := by
    apply mem_prefixVertices.mpr
    have lt := mem_prefixVertices.mp (inPrefix hi)
    change i.val-1 < r
    omega
  have previousBank {i : Fin t} (hi : i ∈ U) : SteinerTreeJoin.previous b < s.bank i := by
    rw [atBank hi]
    change b.val-1 < b.val
    omega
  refine ⟨U,pair,pastCandidates,Finset.card_image_le,?_,?_,?_,?_,?_⟩
  · intro i hi
    have diff : anchor i ≠ prev i := by
      intro eq
      have chosen := s.located (predecessor i) (inPrev hi)
      exact external i (predecessor i) (s.bank (predecessor i)) (eq.symm ▸ chosen)
    exact Finset.card_pair diff
  · have inj : Set.InjOn prev (U : Set (Fin t)) := by
      intro i hi j hj eq
      have same := s.injective (inPrev hi) (inPrev hj) eq
      have vals : i.val-1 = j.val-1 := congrArg Fin.val same
      exact Fin.ext (by have a := posI hi; have b := posI hj; omega)
    refine pair_incidence U anchor prev Δ (fun x => ?_) inj
    have sub : (U.filter fun i => anchor i = x) ⊆ (Finset.univ.filter fun i => anchor i=x) :=
      Finset.filter_subset_filter _ (Finset.subset_univ U)
    exact (Finset.card_le_card sub).trans (repetition x)
  · intro i hi
    exact s.exhausted_in_bank zones disjoint included (inPrefix hi) (posI hi) (previousBank hi)
  · intro i hi x hx
    obtain ⟨fit,edge⟩ := Finset.mem_filter.mp hx
    apply (SteinerCommonNeighborhoods.mem_common _ _).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with e | e
    · exact e.symm ▸ subgraph (anchored i _ x fit)
    · exact (Finset.mem_singleton.mp e).symm ▸ subgraph edge.symm
  · intro i hi
    exact supply i (posI hi) (SteinerTreeJoin.previous b) (s.bank (predecessor i))
      (prev i) (s.located (predecessor i) (inPrev hi))

end SteinerEmbeddingBanks
