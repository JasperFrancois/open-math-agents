import notes.Erdos559.SteinerAnchoredPath
import notes.Erdos559.SteinerCandidateBankSplit

/-!
# An anchored path from unsplit candidate sets

One disjoint bank splitting keeps every candidate set and every
required link set large enough. The occupancy argument then gives
a copy of the path in the original candidate sets.
-/

open Finset SimpleGraph SteinerGreedyPath
open scoped Classical

namespace SteinerEmbeddingBanks

variable {V : Type*}

set_option maxHeartbeats 850000 in
theorem path_of_candidates [Fintype V] [Nonempty V] {t k : ℕ}
    (A : Finset (Sym2 V)) (R : SimpleGraph V) (subgraph : R ≤ fromEdgeSet (A : Set (Sym2 V)))
    {p δ η : ℝ} (margin : 2*δ ≤ η) (good : SteinerCommonNeighborhoods.Uniform 2 p δ A)
    (U : Finset V) (candidate : Fin t → Finset V) (inside : ∀ i, candidate i ⊆ U)
    (anchor : Fin t → V) (Δ : ℕ)
    (repetition : ∀ x : V, ((Finset.univ : Finset (Fin t)).filter fun i => anchor i = x).card ≤ Δ)
    (outside : ∀ i, anchor i ∉ U) (anchored : ∀ i, ∀ x ∈ candidate i, R.Adj x (anchor i))
    (L : ℕ) (large : ∀ i, L ≤ (candidate i).card)
    (link : ∀ i : Fin t, 0 < i.val → ∀ x ∈ candidate (predecessor i),
      L ≤ (SteinerRegularTrimming.links R x (candidate i)).card)
    (positive : 0 < η*(Fintype.card V : ℝ)*p^2)
    (need : η*(Fintype.card V : ℝ)*p^2 ≤ (L : ℝ)/(8*(k+1)))
    (split : (t : ℝ) * ((U.card : ℝ)+1)*(k+1)*(2*Real.exp (-(L : ℝ)/(96*(k+1)))) < 1)
    (limit : Fin (k+1) → ℝ) (base : (t : ℝ) < limit 0)
    (budget : ∀ b : Fin (k+1), 0 < b.val →
      2*((Δ+1 : ℕ) : ℝ)*limit (SteinerTreeJoin.previous b) ≤
        limit b*(η-2*δ)*Fintype.card V*p^2)
    (few : ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4)
    (last : limit (Fin.last k) ≤ 1) :
    ∃ f : (pathGraph t).Copy R, ∀ i, f i ∈ candidate i := by
  let B : Finset (Fin (k+1)) := Finset.univ
  let ids : Finset (Fin t) := Finset.univ
  let needed (i : Fin t) (x : V) := 0 < i.val ∧ x ∈ candidate (predecessor i)
  have cut : (ids.card : ℝ)*((U.card : ℝ)+1)*B.card*
      (2*Real.exp (-(L : ℝ)/(96*(B.card : ℝ)))) < 1 := by
    simpa only [ids,B,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using split
  obtain ⟨zones,disjoint,zonesIn,part,links⟩ :=
    SteinerCandidateBankSplit.split_neighborhoods U B ⟨0,Finset.mem_univ _⟩ ids R candidate needed
      (fun i _ => inside i) L (fun i _ => large i)
      (fun i _ x _ h => link i h.1 x h.2) cut
  let pool (i : Fin t) (b : Fin (k+1)) := candidate i ∩ zones b
  have Bcard : (B.card : ℝ) = k+1 := by simp [B]
  have den : 0 ≤ 8*((k : ℝ)+1) := by positivity
  have start (i : Fin t) (_ : i.val = 0) : (pool i 0).Nonempty := by
    have low := part i (Finset.mem_univ _) 0 (Finset.mem_univ _)
    rw [Bcard] at low
    have enough : η*(Fintype.card V : ℝ)*p^2 ≤ (pool i 0).card :=
      need.trans ((div_le_div_of_nonneg_right (by exact_mod_cast large i) den).trans low)
    exact Finset.card_pos.mp (by exact_mod_cast positive.trans_le enough)
  have supply (i : Fin t) (pos : 0 < i.val) (b c : Fin (k+1))
      (x : V) (hx : x ∈ pool (predecessor i) c) :
      η*(Fintype.card V : ℝ)*p^2 ≤ (neighbors R x (pool i b)).card := by
    have before := (Finset.mem_inter.mp hx).1
    have low := links i (Finset.mem_univ _) x (inside _ before) ⟨pos,before⟩ b (Finset.mem_univ _)
    rw [Bcard] at low
    exact need.trans ((div_le_div_of_nonneg_right (by exact_mod_cast link i pos x before) den).trans low)
  obtain ⟨f,bank,placed⟩ := anchored_path A R subgraph margin good pool zones disjoint
    (fun _ _ => Finset.inter_subset_right) anchor Δ repetition
    (fun i j b h => outside i (inside j (Finset.mem_inter.mp h).1))
    (fun i _ x hx => anchored i x (Finset.mem_inter.mp hx).1)
    start positive supply limit base budget few last
  exact ⟨f,fun i => (Finset.mem_inter.mp (placed i)).1⟩

end SteinerEmbeddingBanks
