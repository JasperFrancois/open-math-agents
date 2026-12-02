import notes.Erdos559.SteinerCommonOverflow
import notes.Erdos559.SteinerTreeJoin

/-!
# Occupancy bounds in all candidate banks

At a higher bank each placement certifies that a set of common
neighbors is already occupied in the preceding bank. The overflow
bound iterates across the banks, leaving the last one empty.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerEmbeddingBanks

variable {V I : Type*}

theorem pair_incidence (U : Finset I) (anchor predecessor : I → V) (Δ : ℕ)
    (repetition : ∀ x : V, (U.filter fun i => anchor i = x).card ≤ Δ)
    (inj : Set.InjOn predecessor (U : Set I)) (x : V) :
    (U.filter fun i => x ∈ ({anchor i,predecessor i} : Finset V)).card ≤ Δ+1 := by
  let A := U.filter fun i => anchor i = x
  let B := U.filter fun i => predecessor i = x
  have sub : (U.filter fun i => x ∈ ({anchor i,predecessor i} : Finset V)) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨inU,point⟩ := Finset.mem_filter.mp hi
    rcases Finset.mem_insert.mp point with eq | eq
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨inU,eq.symm⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨inU,(Finset.mem_singleton.mp eq).symm⟩))
  have b1 : B.card ≤ 1 := by
    by_cases some : B.Nonempty
    · obtain ⟨i,hi⟩ := some
      have into : B ⊆ {i} := by
        intro j hj
        obtain ⟨hiU,hiX⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjU,hjX⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_singleton.mpr (inj hjU hiU (hjX.trans hiX.symm))
      simpa only [Finset.card_singleton] using Finset.card_le_card into
    · simp [Finset.not_nonempty_iff_eq_empty.mp some]
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add (repetition x) b1)

set_option maxHeartbeats 650000 in
/-- For each occupied point in a positive bank there is an index whose
candidate set was exhausted in the previous bank. The certificate may
choose different anchor families for different banks. -/
theorem bank_bounds [Fintype V] {k : ℕ} (A : Finset (Sym2 V))
    {p δ η : ℝ} (margin : 2*δ ≤ η) (good : SteinerCommonNeighborhoods.Uniform 2 p δ A)
    (used : Fin (k+1) → Finset V) (limit : Fin (k+1) → ℝ) (Δ : ℕ) (Δpos : 0 < Δ)
    (base : ((used 0).card : ℝ) < limit 0)
    (budget : ∀ b : Fin (k+1), 0 < b.val →
      2*(Δ : ℝ)*limit (SteinerTreeJoin.previous b) ≤
        limit b*(η-2*δ)*Fintype.card V*p^2)
    (few : ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4)
    (certificates : ∀ b : Fin (k+1), 0 < b.val → ∃ U : Finset I,
      ∃ (anchor candidates : I → Finset V),
        (used b).card ≤ U.card ∧
        (∀ i ∈ U, (anchor i).card = 2) ∧
        (∀ x : V, (U.filter fun i => x ∈ anchor i).card ≤ Δ) ∧
        (∀ i ∈ U, candidates i ⊆ used (SteinerTreeJoin.previous b)) ∧
        (∀ i ∈ U, candidates i ⊆ SteinerCommonNeighborhoods.common
          (fromEdgeSet (A : Set (Sym2 V))) (anchor i)) ∧
        (∀ i ∈ U, η*(Fintype.card V : ℝ)*p^2 ≤ (candidates i).card)) :
    ∀ b, ((used b).card : ℝ) < limit b := by
  intro b
  induction b using (measure fun b : Fin (k+1) => b.val).wf.induction with
  | h b ih =>
    by_cases pos : 0 < b.val
    · obtain ⟨U,anchor,R,cover,size,multiplicity,exhausted,attached,supply⟩ := certificates b pos
      have down : (SteinerTreeJoin.previous b).val < b.val := by
        change b.val-1 < b.val
        omega
      have prev := ih (SteinerTreeJoin.previous b) down
      have posΔ : (0 : ℝ) < Δ := by exact_mod_cast Δpos
      have lower := mul_lt_mul_of_pos_left prev (show 0 < (2:ℝ)*Δ by positivity)
      have marginM : 0 ≤ (η-2*δ)*(Fintype.card V : ℝ)*p^2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr margin) (Nat.cast_nonneg _)) (sq_nonneg _)
      have rounded : limit b*(η-2*δ)*(Fintype.card V : ℝ)*p^2 ≤
          (⌈limit b⌉₊ : ℝ)*(η-2*δ)*(Fintype.card V : ℝ)*p^2 := by
        have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (limit b)) marginM
        linarith only [h]
      apply Nat.lt_ceil.mp
      exact cover.trans_lt (SteinerCommonNeighborhoods.overflow_below A margin good U anchor R
        (used (SteinerTreeJoin.previous b)) Δ ⌈limit b⌉₊ size multiplicity (few b pos)
        exhausted attached supply (lower.trans_le ((budget b pos).trans rounded)))
    · have eq : b = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos pos)
      exact eq.symm ▸ base

theorem unused_of_one {k : ℕ} (used : Fin (k+1) → Finset V) (limit : Fin (k+1) → ℝ)
    (bounds : ∀ b, ((used b).card : ℝ) < limit b) (last : limit (Fin.last k) ≤ 1) :
    used (Fin.last k) = ∅ := by
  apply Finset.card_eq_zero.mp
  have h : ((used (Fin.last k)).card : ℝ) < 1 := (bounds (Fin.last k)).trans_le last
  have hn : (used (Fin.last k)).card < 1 := by exact_mod_cast h
  omega

end SteinerEmbeddingBanks
