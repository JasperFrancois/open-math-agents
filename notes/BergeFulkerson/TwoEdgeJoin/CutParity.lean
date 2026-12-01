import TwoEdgeJoin
import Mathlib.Data.Fintype.Card

/-!
# Parity of the two links in a two-edge join

A perfect matching leaves an even number of vertices on the finite left side
matched internally. If the left side has even order, exactly one crossing edge
cannot occur. The right side may be infinite.
-/

open SimpleGraph TwoEdgeJoin

namespace CutParity

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (c d : W) (P : (join G H a b c d).Subgraph)

private theorem no_single (perfect : P.IsPerfectMatching) (evenLeft : Even (Fintype.card V))
    (x : V) (y : W) (crosses : P.Adj (.inl x) (.inr y))
    (onlyCross : ∀ u w, P.Adj (.inl u) (.inr w) → u = x) : False := by
  classical
  let internal : G.Subgraph := {
    verts := {u | ∃ v, P.Adj (.inl u) (.inl v)}
    Adj := fun u v => P.Adj (.inl u) (.inl v)
    adj_sub := fun h => ((join_inl_inl G H a b c d _ _).mp h.adj_sub).1
    edge_vert := fun h => ⟨_, h⟩
    symm := ⟨fun _ _ h => P.adj_symm h⟩ }
  have matching : internal.IsMatching := by
    rintro u ⟨v,hv⟩
    refine ⟨v,hv,?_⟩
    intro w hw
    exact Sum.inl.inj (perfect.1.eq_of_adj_left hw hv)
  have covers (u : V) : u ∈ internal.verts ↔ u ≠ x := by
    constructor
    · rintro ⟨v,hv⟩ rfl
      cases perfect.1.eq_of_adj_left hv crosses
    · intro ne
      obtain ⟨v|w, hv, _⟩ := Subgraph.isPerfectMatching_iff.mp perfect (.inl u)
      · exact ⟨v,hv⟩
      · exact (ne (onlyCross u w hv)).elim
  have eq := Fintype.card_congr (Equiv.subtypeEquivRight covers)
  have size := Fintype.card_subtype_compl (fun u : V => u = x)
  rw [Fintype.card_subtype_eq] at size
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨k, hk⟩ := matching.even_card
  obtain ⟨l, hl⟩ := evenLeft
  rw [Set.toFinset_card] at hk
  change Fintype.card internal.verts = Fintype.card {u : V // u ≠ x} at eq
  simp only [← Nat.card_eq_fintype_card] at eq size hk hl positive
  have count : k + k = Nat.card V - 1 := hk.symm.trans (eq.trans size)
  have gap : (k + k) + 1 = l + l := by rw [count, Nat.sub_add_cancel positive, hl]
  have parity := congrArg (fun n : ℕ => n % 2) gap
  simp [← two_mul, Nat.add_mod] at parity

/-- Every perfect matching selects both crossing links together when the left side has even order. -/
theorem links_iff (perfect : P.IsPerfectMatching) (evenLeft : Even (Fintype.card V)) :
    P.Adj (.inl a) (.inr c) ↔ P.Adj (.inl b) (.inr d) := by
  constructor
  · intro ac
    by_contra bd
    apply no_single G H a b c d P perfect evenLeft a c ac
    intro u w hw
    rcases (join_inl_inr G H a b c d u w).mp hw.adj_sub with h | ⟨rfl,rfl⟩
    · exact h.1
    · exact (bd hw).elim
  · intro bd
    by_contra ac
    apply no_single G H a b c d P perfect evenLeft b d bd
    intro u w hw
    rcases (join_inl_inr G H a b c d u w).mp hw.adj_sub with ⟨rfl,rfl⟩ | h
    · exact (ac hw).elim
    · exact h.1

end CutParity
