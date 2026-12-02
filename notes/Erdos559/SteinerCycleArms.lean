import notes.Erdos559.SteinerSubcutTransfer
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Hasse
import notes.Erdos559.SteinerGreedyPath
import notes.Erdos559.SteinerCycleCandidates
import notes.Erdos559.SteinerRegularTrimming

/-!
# Growth of an arm of a long cycle

The endpoint sets retain exactly the vertices accessible by a path that
uses one vertex in each successive pool. Small endpoint sets expand
until the regularity threshold is reached. Regularity then leaves fewer
than an epsilon fraction of the final pool inaccessible.

This is the deterministic arm argument in Conlon, Nenadov and Trujić,
*The size-Ramsey number of cubic graphs*, Lemma 4.2
(https://arxiv.org/abs/2110.01897).
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerCycleArms

variable {V : Type*}

noncomputable def nextEndpoints (G : SimpleGraph V) (X Y : Finset V) : Finset V :=
  Y.filter fun y => ∃ x ∈ X, G.Adj x y

theorem mem_nextEndpoints {G : SimpleGraph V} {X Y : Finset V} {y : V} :
    y ∈ nextEndpoints G X Y ↔ y ∈ Y ∧ ∃ x ∈ X, G.Adj x y :=
  Finset.mem_filter

theorem nextEndpoints_subset (G : SimpleGraph V) (X Y : Finset V) :
    nextEndpoints G X Y ⊆ Y := fun _ h => (mem_nextEndpoints.mp h).1

theorem nextEndpoints_mono {G : SimpleGraph V} {X X' Y Y' : Finset V}
    (hx : X ⊆ X') (hy : Y ⊆ Y') :
    nextEndpoints G X Y ⊆ nextEndpoints G X' Y' := by
  intro y h
  obtain ⟨iny, x, inx, edge⟩ := mem_nextEndpoints.mp h
  exact mem_nextEndpoints.mpr ⟨hy iny, x, hx inx, edge⟩

noncomputable def reached (G : SimpleGraph V) (pool : ℕ → Finset V) (start : V) :
    ℕ → Finset V
  | 0 => {start}
  | j+1 => nextEndpoints G (reached G pool start j) (pool (j+1))

theorem reached_subset (G : SimpleGraph V) (pool : ℕ → Finset V) {start : V}
    (ini : start ∈ pool 0) : ∀ j, reached G pool start j ⊆ pool j
  | 0 => fun x h => by
    have eq : x = start := Finset.mem_singleton.mp h
    exact eq.symm ▸ ini
  | j+1 => nextEndpoints_subset _ _ _

/-- All vertices in the endpoint set have witnesses using consecutive pools,
and every such witness ends in the endpoint set. -/
theorem mem_reached_iff (G : SimpleGraph V) (pool : ℕ → Finset V) {start : V}
    (ini : start ∈ pool 0) (j : ℕ) {y : V} :
    y ∈ reached G pool start j ↔
      ∃ f : ℕ → V, f 0 = start ∧ f j = y ∧
        (∀ i ≤ j, f i ∈ pool i) ∧ (∀ i < j, G.Adj (f i) (f (i+1))) := by
  induction j generalizing y with
  | zero =>
    change y ∈ ({start} : Finset V) ↔ _
    rw [Finset.mem_singleton]
    constructor
    · intro eq
      refine ⟨fun _ => start, rfl, eq.symm, ?_, ?_⟩
      · intro i hi
        have eq : i = 0 := by omega
        simpa only [eq] using ini
      · intro i hi
        omega
    · rintro ⟨f, first, last, _, _⟩
      exact last.symm.trans first
  | succ j ih =>
    change y ∈ nextEndpoints G (reached G pool start j) (pool (j+1)) ↔ _
    rw [mem_nextEndpoints]
    constructor
    · rintro ⟨iny, x, hx, edge⟩
      obtain ⟨f, first, last, place, adj⟩ := ih.mp hx
      let g (i : ℕ) := if i = j+1 then y else f i
      have gprev (i : ℕ) (hi : i ≤ j) : g i = f i := if_neg (by omega)
      have glast : g (j+1) = y := if_pos rfl
      refine ⟨g, (gprev 0 (Nat.zero_le _)).trans first, glast, ?_, ?_⟩
      · intro i hi
        by_cases eq : i = j+1
        · subst i
          rwa [glast]
        · rw [gprev i (by omega)]
          exact place i (by omega)
      · intro i hi
        by_cases eq : i = j
        · subst i
          rw [gprev j le_rfl, glast, last]
          exact edge
        · rw [gprev i (by omega), gprev (i+1) (by omega)]
          exact adj i (by omega)
    · rintro ⟨g, first, last, place, adj⟩
      refine ⟨last ▸ place (j+1) le_rfl, g j, ih.mpr ⟨g, first, rfl, ?_, ?_⟩, ?_⟩
      · exact fun i hi => place i (hi.trans (Nat.le_succ j))
      · exact fun i hi => adj i (hi.trans (Nat.lt_succ_self j))
      · rw [← last]
        exact adj j (Nat.lt_succ_self j)

/-- Disjoint levels turn an endpoint witness into a candidate-preserving
copy of the exact path graph. -/
theorem path_of_reached (G : SimpleGraph V) (pool : ℕ → Finset V) {start y : V}
    {j : ℕ} (ini : start ∈ pool 0) (hy : y ∈ reached G pool start j)
    (apart : ∀ i ≤ j, ∀ b ≤ j, i ≠ b → Disjoint (pool i) (pool b)) :
    ∃ f : (pathGraph (j+1)).Copy G, f 0 = start ∧ f (Fin.last j) = y ∧
      ∀ i, f i ∈ pool i.val := by
  obtain ⟨f, first, last, fits, step⟩ := (mem_reached_iff G pool ini j).mp hy
  let hom : pathGraph (j+1) →g G := ⟨fun i => f i.val, ?_⟩
  · have inj : Function.Injective hom := by
      intro i b eq
      by_contra ne
      have e : i.val ≠ b.val := fun h => ne (Fin.ext h)
      have ai := Nat.le_of_lt_succ i.isLt
      have ab := Nat.le_of_lt_succ b.isLt
      have valEq : f i.val = f b.val := eq
      exact Finset.disjoint_left.mp (apart i.val ai b.val ab e) (fits _ ai) (valEq.symm ▸ fits _ ab)
    exact ⟨hom.toCopy inj, first, last, fun i => fits _ (Nat.le_of_lt_succ i.isLt)⟩
  · intro i b edge
    rcases pathGraph_adj.mp edge with h | h
    · rw [← h]
      have lt := b.isLt
      exact step i.val (by omega)
    · rw [← h]
      have lt := i.isLt
      exact (step b.val (by omega)).symm

/-- Once a set reaches the regularity threshold, its next endpoints
cover all but an epsilon fraction of the next pool. -/
theorem unreached_lt_of_regular {G : SimpleGraph V} {X Y S : Finset V}
    {ε p : ℝ} (reg : SparsePairs.Regular G ε p X Y)
    (dense : ε*p < SparsePairs.density G X Y) (sub : S ⊆ X)
    (large : ε*(X.card:ℝ) ≤ S.card) :
    (((Y \ nextEndpoints G S Y).card : ℝ)) < ε*(Y.card:ℝ) := by
  let U := Y \ nextEndpoints G S Y
  by_contra! h
  have empty : G.interedges S U = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ edge
    obtain ⟨ina, hu, adj⟩ := G.mk_mem_interedges_iff.mp edge
    obtain ⟨inY, missed⟩ := Finset.mem_sdiff.mp hu
    exact missed (mem_nextEndpoints.mpr ⟨inY, a, ina, adj⟩)
  have zero : SparsePairs.density G S U = 0 := by simp [SparsePairs.density, empty]
  have estimate := reg.2 S sub U Finset.sdiff_subset large h
  rw [zero, zero_sub, abs_neg, abs_of_nonneg (SparsePairs.density_nonneg G X Y)] at estimate
  exact (not_le_of_gt dense) estimate

theorem large_of_regular {G : SimpleGraph V} {X Y S : Finset V}
    {ε p : ℝ} (half : ε ≤ 1/2)
    (reg : SparsePairs.Regular G ε p X Y)
    (dense : ε*p < SparsePairs.density G X Y) (sub : S ⊆ X)
    (large : ε*(X.card:ℝ) ≤ S.card) :
    ε*(Y.card:ℝ) ≤ (nextEndpoints G S Y).card := by
  have lost := unreached_lt_of_regular reg dense sub large
  have sum : (((Y \ nextEndpoints G S Y).card : ℝ)) + (nextEndpoints G S Y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (nextEndpoints_subset G S Y)
  have halfBound := mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (α := ℝ) Y.card)
  linarith only [lost,sum,halfBound]

/-- At stage `j+1`, the reachable set has grown from the initial
link margin by the factor `R^j`, up to the regularity threshold. -/
theorem growth_bound (G : SimpleGraph V) (pool : ℕ → Finset V) {start : V}
    (ini : start ∈ pool 0) (N steps : ℕ) (Npos : 0 < N)
    (size : ∀ i ≤ steps+1, (pool i).card = N)
    {ε p R L : ℝ} (eps : 0 < ε) (half : ε ≤ 1/2) (Rpos : 0 < R) (Lpos : 0 < L)
    (link : L ≤ (nextEndpoints G ({start} : Finset V) (pool 1)).card)
    (expand : ∀ i < steps+1, ∀ X ⊆ pool i, X.Nonempty →
      (X.card:ℝ) < ε*N → min (R*X.card) (ε*N) ≤ (nextEndpoints G X (pool (i+1))).card)
    (regular : ∀ i < steps+1, SparsePairs.Regular G ε p (pool i) (pool (i+1)))
    (dense : ∀ i < steps+1, ε*p < SparsePairs.density G (pool i) (pool (i+1))) :
    ∀ j ≤ steps, min (R^j*L) (ε*N) ≤ (reached G pool start (j+1)).card := by
  intro j
  induction j with
  | zero =>
    intro _
    have atStart : min (R^0*L) (ε*N) ≤ L := by simp
    exact atStart.trans link
  | succ j ih =>
    intro hj
    have prev := ih (by omega)
    let X := reached G pool start (j+1)
    have sub : X ⊆ pool (j+1) := reached_subset G pool ini (j+1)
    change min (R^j*L) (ε*N) ≤ (X.card:ℝ) at prev
    change min (R^(j+1)*L) (ε*N) ≤ (nextEndpoints G X (pool (j+1+1))).card
    have current : j+1 < steps+1 := by omega
    by_cases large : ε*(N:ℝ) ≤ X.card
    · have largeX : ε*((pool (j+1)).card:ℝ) ≤ X.card := by
        rw [size _ (by omega)]
        exact large
      have many := large_of_regular half (regular _ current) (dense _ current) sub largeX
      rw [size _ (by omega)] at many
      exact le_trans (min_le_right _ _) many
    · have epN : 0 < ε*(N:ℝ) :=
        mul_pos eps (by exact_mod_cast Npos)
      have pos : 0 < (X.card:ℝ) :=
        (lt_min (mul_pos (pow_pos Rpos _) Lpos) epN).trans_le prev
      have ne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast pos)
      have small : (X.card:ℝ) < ε*N := lt_of_not_ge large
      have prevL : R^j*L ≤ (X.card:ℝ) := by
        rcases le_total (R^j*L) (ε*(N:ℝ)) with h | h
        · simpa only [min_eq_left h] using prev
        · have bad : ε*(N:ℝ) ≤ X.card := by simpa only [min_eq_right h] using prev
          exact (large bad).elim
      have mult := mul_le_mul_of_nonneg_left prevL Rpos.le
      have same : R^(j+1)*L = R*(R^j*L) := by rw [pow_succ]; ring
      rw [same]
      exact (min_le_min_right _ mult).trans (expand _ current X sub ne small)

/-- The last growth step crosses the regularity threshold under the stated
budget. One more regular pair leaves fewer than an epsilon fraction of
unreachable endpoints. -/
theorem arm_reaches_most (G : SimpleGraph V) (pool : ℕ → Finset V) {start : V}
    (ini : start ∈ pool 0) (N steps : ℕ) (Npos : 0 < N)
    (size : ∀ i ≤ steps+2, (pool i).card = N)
    {ε p R L : ℝ} (eps : 0 < ε) (half : ε ≤ 1/2) (Rpos : 0 < R) (Lpos : 0 < L)
    (link : L ≤ (nextEndpoints G ({start} : Finset V) (pool 1)).card)
    (expand : ∀ i < steps+1, ∀ X ⊆ pool i, X.Nonempty →
      (X.card:ℝ) < ε*N → min (R*X.card) (ε*N) ≤ (nextEndpoints G X (pool (i+1))).card)
    (regular : ∀ i < steps+2, SparsePairs.Regular G ε p (pool i) (pool (i+1)))
    (dense : ∀ i < steps+2, ε*p < SparsePairs.density G (pool i) (pool (i+1)))
    (budget : ε*(N:ℝ) ≤ R^steps*L) :
    (((pool (steps+2) \ reached G pool start (steps+2)).card:ℝ)) < ε*N := by
  have large := growth_bound G pool ini N steps Npos (fun i hi => size i (by omega))
    eps half Rpos Lpos link expand (fun i hi => regular i (by omega)) (fun i hi => dense i (by omega)) steps le_rfl
  rw [min_eq_right budget] at large
  have c : steps+1 < steps+2 := by omega
  have large' : ε*((pool (steps+1)).card:ℝ) ≤ (reached G pool start (steps+1)).card := by
    rwa [size _ (by omega)]
  have cut := unreached_lt_of_regular (regular _ c) (dense _ c)
    (reached_subset G pool ini (steps+1)) large'
  rw [size (steps+1+1) (by omega)] at cut
  exact cut

/-- Reverse a path without changing its vertex image. -/
def reverseCopy (G : SimpleGraph V) (n : ℕ) (f : (pathGraph n).Copy G) :
    (pathGraph n).Copy G := by
  let hom : pathGraph n →g G := ⟨fun i => f i.rev, ?_⟩
  · exact hom.toCopy (f.injective.comp Fin.rev_injective)
  · intro i j e
    apply f.toHom.map_adj
    rw [pathGraph_adj]
    rcases pathGraph_adj.mp e with h | h
    · right
      have hi := i.isLt
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega
    · left
      have hi := i.isLt
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega

@[simp] theorem reverseCopy_apply (G : SimpleGraph V) (n : ℕ)
    (f : (pathGraph n).Copy G) (i : Fin n) : reverseCopy G n f i = f i.rev := rfl

/-- All vertices reserved for the two arms. The middle-path interior
will avoid this set, while its endpoints belong to the reached sets. -/
noncomputable def reserved (left right : ℕ → Finset V) (l r : ℕ) : Finset V :=
  ((Finset.range (l+1)).biUnion left) ∪ ((Finset.range (r+1)).biUnion right)

theorem left_subset_reserved (left right : ℕ → Finset V) {l r i : ℕ} (hi : i ≤ l) :
    left i ⊆ reserved left right l r := by
  intro x hx
  exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hx⟩))

theorem right_subset_reserved (left right : ℕ → Finset V) {l r i : ℕ} (hi : i ≤ r) :
    right i ⊆ reserved left right l r := by
  intro x hx
  exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hx⟩))

noncomputable def middleCandidates (G : SimpleGraph V) (pool left right : ℕ → Finset V)
    (start : V) (l m r : ℕ) (i : Fin (m+1)) : Finset V :=
  if i.val = 0 then reached G left start l
  else if i.val = m then reached G right start r
  else pool (l+i.val) \ reserved left right l r

set_option maxHeartbeats 850000 in
/-- Given a middle path with the reached sets as endpoints and the
reserved vertices removed from its interior pools, close the cycle.
The right arm was explored in reverse cyclic order. All hypotheses
on the three images are discharged from the pool constraints. -/
theorem stitch_reachable_arms (G : SimpleGraph V) (pool left right : ℕ → Finset V)
    (start : V) (l m r : ℕ) (lp : 0<l) (mp : 0<m) (rp : 0<r)
    (iniL : start ∈ left 0) (iniR : start ∈ right 0)
    (leftFits : ∀ i ≤ l, left i ⊆ pool i)
    (rightFits : ∀ i ≤ r, 0 < i → right i ⊆ pool (l+m+r-i))
    (apartL : ∀ i ≤ l, ∀ j ≤ l, i ≠ j → Disjoint (left i) (left j))
    (apartR : ∀ i ≤ r, ∀ j ≤ r, i ≠ j → Disjoint (right i) (right j))
    (apartLR : ∀ i ≤ l, ∀ j ≤ r, 0 < j → Disjoint (left i) (right j))
    (M : (pathGraph (m+1)).Copy G)
    (mFits : ∀ i, M i ∈ middleCandidates G pool left right start l m r i) :
    ∃ f : (cycleGraph (l+m+r)).Copy G, ∀ i, f i ∈ pool i.val := by
  have reachedL : M 0 ∈ reached G left start l := by
    simpa [middleCandidates] using mFits 0
  have reachedR : M (Fin.last m) ∈ reached G right start r := by
    simpa [middleCandidates,Fin.val_last,Nat.ne_of_gt mp] using mFits (Fin.last m)
  obtain ⟨L, firstL, lastL, fitL⟩ := path_of_reached G left iniL reachedL apartL
  obtain ⟨B, firstB, lastB, fitB⟩ := path_of_reached G right iniR reachedR apartR
  let A := reverseCopy G (r+1) B
  have joinM : M (Fin.last m) = A 0 := by
    change M (Fin.last m) = B ((0 : Fin (r+1)).rev)
    have z : ((0 : Fin (r+1)).rev) = Fin.last r := by
      apply Fin.ext
      simp
    rw [z,lastB]
  have joinA : A (Fin.last r) = L 0 := by
    change B (Fin.last r).rev = L 0
    rw [Fin.rev_last,firstB,firstL]
  have mInterior (j : Fin (m+1)) (h : 0 < j.val) (hm : j.val < m) :
      M j ∈ pool (l+j.val) \ reserved left right l r := by
    simpa only [middleCandidates,if_neg (Nat.ne_of_gt h),if_neg (Nat.ne_of_lt hm)] using mFits j
  have memL {x : V} (hx : x ∈ SteinerGreedyPath.halfOpen L) :
      ∃ i < l, x ∈ left i := by
    obtain ⟨i,eq⟩ := hx
    refine ⟨i.val,i.isLt,?_⟩
    rw [← eq]
    exact fitL i.castSucc
  have memA {x : V} (hx : x ∈ SteinerGreedyPath.halfOpen A) :
      ∃ i ≤ r, 0 < i ∧ x ∈ right i := by
    obtain ⟨i,eq⟩ := hx
    let j := (i.castSucc : Fin (r+1)).rev
    have pos : 0 < j.val := by
      change 0 < (i.castSucc : Fin (r+1)).rev.val
      rw [Fin.val_rev]
      have h := i.isLt
      change 0 < r+1-(i.val+1)
      omega
    refine ⟨j.val,Nat.le_of_lt_succ j.isLt,pos,?_⟩
    rw [← eq]
    exact fitB j
  have mStart : M 0 ∈ left l := reached_subset G left iniL l reachedL
  have memM {x : V} (hx : x ∈ SteinerGreedyPath.halfOpen M) :
      x ∈ left l ∨ x ∉ reserved left right l r := by
    obtain ⟨j,eq⟩ := hx
    change M j.castSucc = x at eq
    by_cases zero : j.val = 0
    · have h : (j.castSucc : Fin (m+1)) = 0 := Fin.ext zero
      rw [h] at eq
      exact .inl (eq ▸ mStart)
    · have pos : 0<j.val := Nat.pos_of_ne_zero zero
      exact .inr (eq ▸ (Finset.mem_sdiff.mp (mInterior j.castSucc pos j.isLt)).2)
  have disLM : Disjoint (SteinerGreedyPath.halfOpen L) (SteinerGreedyPath.halfOpen M) := by
    apply Set.disjoint_left.mpr
    intro x hL hM
    obtain ⟨i,hi,inL⟩ := memL hL
    rcases memM hM with inM | outM
    · exact Finset.disjoint_left.mp (apartL i hi.le l le_rfl (Nat.ne_of_lt hi)) inL inM
    · exact outM (left_subset_reserved left right hi.le inL)
  have disLA : Disjoint (SteinerGreedyPath.halfOpen L) (SteinerGreedyPath.halfOpen A) := by
    apply Set.disjoint_left.mpr
    intro x hL hA
    obtain ⟨i,hi,inL⟩ := memL hL
    obtain ⟨j,hj,pos,inA⟩ := memA hA
    exact Finset.disjoint_left.mp (apartLR i hi.le j hj pos) inL inA
  have disMA : Disjoint (SteinerGreedyPath.halfOpen M) (SteinerGreedyPath.halfOpen A) := by
    apply Set.disjoint_left.mpr
    intro x hM hA
    obtain ⟨j,hj,pos,inA⟩ := memA hA
    rcases memM hM with inM | outM
    · exact Finset.disjoint_left.mp (apartLR l le_rfl j hj pos) inM inA
    · exact outM (right_subset_reserved left right hj inA)
  exact SteinerGreedyPath.stitch_cycle G l m r lp mp rp L M A lastL joinM joinA disLM disLA disMA
    (fun i => (pool i.val : Set V))
    (fun i hi => leftFits i.val hi.le (fitL ⟨i.val,by omega⟩))
    (by
      intro i lo hi
      let j : Fin (m+1) := ⟨i.val-l,by omega⟩
      change M j ∈ pool i.val
      have eq : l+j.val = i.val := by dsimp [j]; omega
      by_cases zero : j.val = 0
      · have j0 : j = 0 := Fin.ext zero
        have iL : i.val = l := by omega
        rw [j0,iL]
        exact leftFits l le_rfl mStart
      · have pos : 0<j.val := Nat.pos_of_ne_zero zero
        have jm : j.val < m := by dsimp [j]; omega
        have valid := (Finset.mem_sdiff.mp (mInterior j pos jm)).1
        rwa [eq] at valid)
    (by
      intro i lo
      let j : Fin (r+1) := ⟨i.val-(l+m),by have hi := i.isLt; omega⟩
      have jrev : j.rev.val = l+m+r-i.val := by
        rw [Fin.val_rev]
        dsimp [j]
        have hi := i.isLt
        omega
      have pos : 0<j.rev.val := by rw [jrev]; have hi := i.isLt; omega
      have eq : l+m+r-j.rev.val = i.val := by rw [jrev]; have hi := i.isLt; omega
      have valid := rightFits j.rev.val (Nat.le_of_lt_succ j.rev.isLt) pos (fitB j.rev)
      rwa [eq] at valid)

/-- Equal-sized disjoint slices for both arms. Only their starting
pool is shared, so the reserved union costs at most one slice per
arm level and one slice for the common start. -/
structure Reservation (pool : ℕ → Finset V) (l m r width : ℕ) where
  left : ℕ → Finset V
  right : ℕ → Finset V
  root : left 0 = right 0
  left_fits : ∀ i ≤ l, left i ⊆ pool i
  right_fits : ∀ i ≤ r, 0 < i → right i ⊆ pool (l+m+r-i)
  left_size : ∀ i ≤ l, (left i).card = width
  right_size : ∀ i ≤ r, (right i).card = width
  apart_left : ∀ i ≤ l, ∀ j ≤ l, i ≠ j → Disjoint (left i) (left j)
  apart_right : ∀ i ≤ r, ∀ j ≤ r, i ≠ j → Disjoint (right i) (right j)
  apart_across : ∀ i ≤ l, ∀ j ≤ r, 0 < j → Disjoint (left i) (right j)
  reserved_bound : (reserved left right l r).card ≤ (l+r+1)*width

set_option maxHeartbeats 850000 in
theorem reserve_disjoint_arms (pool : ℕ → Finset V) (l m r M width : ℕ)
    (mp : 0 < m) (rp : 0 < r)
    (size : ∀ i < l+m+r, (pool i).card = M)
    (room : (l+r+1)*width ≤ M) :
    Nonempty (Reservation pool l m r width) := by
  let near := Finset.range (l+1)
  let far := (Finset.range r).image fun j => l+m+j
  let levels := near ∪ far
  have far_size : far.card = r := by
    dsimp [far]
    rw [Finset.card_image_of_injective _ (fun i j eq => by omega), Finset.card_range]
  have sep : Disjoint near far := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have low := Finset.mem_range.mp hi
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hj
    omega
  have count : levels.card = l+r+1 := by
    change (near ∪ far).card = l+r+1
    rw [Finset.card_union_of_disjoint sep,far_size]
    dsimp [near]
    rw [Finset.card_range]
    omega
  have good (i : ℕ) (hi : i ∈ levels) : levels.card*width ≤ (pool i).card := by
    have valid : i < l+m+r := by
      rcases Finset.mem_union.mp hi with h | h
      · have low := Finset.mem_range.mp h
        omega
      · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
        have jr := Finset.mem_range.mp hj
        omega
    rwa [count,size i valid]
  obtain ⟨chosen,apart,chosenFits⟩ := SteinerCycleCandidates.disjoint_subsets levels pool width good
  let label (i : ℕ) := if i=0 then 0 else l+m+r-i
  let left := chosen
  let right := chosen ∘ label
  have leftMem (i : ℕ) (hi : i ≤ l) : i ∈ levels :=
    Finset.mem_union.mpr (.inl (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have rightMem (i : ℕ) (hi : i ≤ r) : label i ∈ levels := by
    by_cases zero : i=0
    · simpa only [label,if_pos zero] using leftMem 0 (Nat.zero_le _)
    · rw [show label i = l+m+r-i from if_neg zero]
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨r-i,Finset.mem_range.mpr (by omega),by omega⟩))
  have tailLabel (i : ℕ) (hi : 0 < i) : label i = l+m+r-i := if_neg (Nat.ne_of_gt hi)
  have noEq (i j : ℕ) (hi : i ≤ r) (hj : j ≤ r) (ne : i ≠ j) : label i ≠ label j := by
    intro eq
    by_cases iz : i=0 <;> by_cases jz : j=0
    · exact ne (iz.trans jz.symm)
    · rw [show label i=0 from if_pos iz, show label j=l+m+r-j from if_neg jz] at eq
      omega
    · rw [show label i=l+m+r-i from if_neg iz, show label j=0 from if_pos jz] at eq
      omega
    · rw [show label i=l+m+r-i from if_neg iz, show label j=l+m+r-j from if_neg jz] at eq
      omega
  have within : reserved left right l r ⊆ levels.biUnion chosen := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i,leftMem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),xi⟩
    · obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr
        ⟨label i,rightMem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),xi⟩
  have total : (levels.biUnion chosen).card = (l+r+1)*width := by
    rw [Finset.card_biUnion apart, ← count]
    exact Finset.sum_const_nat (fun i hi => (chosenFits i hi).2)
  refine ⟨⟨left,right,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rfl
  · exact fun i hi => (chosenFits i (leftMem i hi)).1
  · intro i hi pos
    have h := (chosenFits (label i) (rightMem i hi)).1
    change chosen (label i) ⊆ _
    rw [← tailLabel i pos]
    exact h
  · exact fun i hi => (chosenFits i (leftMem i hi)).2
  · exact fun i hi => (chosenFits (label i) (rightMem i hi)).2
  · exact fun i hi j hj ne => apart (leftMem i hi) (leftMem j hj) ne
  · exact fun i hi j hj ne => apart (rightMem i hi) (rightMem j hj) (noEq i j hi hj ne)
  · intro i hi j hj pos
    have ne : i ≠ label j := by
      intro eq
      rw [tailLabel j pos] at eq
      omega
    exact apart (leftMem i hi) (rightMem j hj) ne
  · exact (Finset.card_le_card within).trans_eq total

theorem interior_after_reservation {pool : ℕ → Finset V} {l m r width : ℕ}
    (reservation : Reservation pool l m r width) (i : ℕ) :
    (pool i).card - (l+r+1)*width ≤
      (pool i \ reserved reservation.left reservation.right l r).card := by
  have available := Finset.card_le_card_sdiff_add_card (s:=pool i)
    (t:=reserved reservation.left reservation.right l r)
  have budget := reservation.reserved_bound
  omega

/-- Reaching a threshold measured in vertices is enough for all
subsequent levels, even if those levels have different sizes. -/
theorem growth_to_threshold (G : SimpleGraph V) (pool : ℕ → Finset V) {start : V}
    (ini : start ∈ pool 0) (steps : ℕ) {ε p R L cutoff : ℝ}
    (cutPos : 0 < cutoff) (Rpos : 0 < R) (Lpos : 0 < L)
    (link : L ≤ (nextEndpoints G ({start} : Finset V) (pool 1)).card)
    (expand : ∀ i < steps+1, ∀ X ⊆ pool i, X.Nonempty →
      (X.card:ℝ) < cutoff → min (R*X.card) cutoff ≤ (nextEndpoints G X (pool (i+1))).card)
    (meets : ∀ i < steps+1, ε*((pool i).card:ℝ) ≤ cutoff)
    (retains : ∀ i < steps+1, cutoff ≤ (1-ε)*((pool (i+1)).card:ℝ))
    (regular : ∀ i < steps+1, SparsePairs.Regular G ε p (pool i) (pool (i+1)))
    (dense : ∀ i < steps+1, ε*p < SparsePairs.density G (pool i) (pool (i+1))) :
    ∀ j ≤ steps, min (R^j*L) cutoff ≤ (reached G pool start (j+1)).card := by
  intro j
  induction j with
  | zero =>
    intro _
    have atStart : min (R^0*L) cutoff ≤ L := by simp
    exact atStart.trans link
  | succ j ih =>
    intro hj
    have prev := ih (by omega)
    let X := reached G pool start (j+1)
    have sub : X ⊆ pool (j+1) := reached_subset G pool ini (j+1)
    change min (R^j*L) cutoff ≤ (X.card:ℝ) at prev
    change min (R^(j+1)*L) cutoff ≤ (nextEndpoints G X (pool (j+1+1))).card
    have current : j+1 < steps+1 := by omega
    by_cases large : cutoff ≤ (X.card:ℝ)
    · have largeX := (meets _ current).trans large
      have lost := unreached_lt_of_regular (regular _ current) (dense _ current) sub largeX
      let Y := pool (j+1+1)
      change (((Y \ nextEndpoints G X Y).card:ℝ)) < ε*(Y.card:ℝ) at lost
      have sum : (((Y \ nextEndpoints G X Y).card:ℝ)) + (nextEndpoints G X Y).card = Y.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (nextEndpoints_subset G X Y)
      have cap : cutoff ≤ (1-ε)*(Y.card:ℝ) := retains _ current
      have many : cutoff ≤ (nextEndpoints G X Y).card := by linarith only [lost,sum,cap]
      exact (min_le_right _ _).trans many
    · have pos : 0 < (X.card:ℝ) :=
        (lt_min (mul_pos (pow_pos Rpos _) Lpos) cutPos).trans_le prev
      have ne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast pos)
      have small : (X.card:ℝ) < cutoff := lt_of_not_ge large
      have prevL : R^j*L ≤ (X.card:ℝ) := by
        rcases le_total (R^j*L) cutoff with h | h
        · simpa only [min_eq_left h] using prev
        · have bad : cutoff ≤ X.card := by simpa only [min_eq_right h] using prev
          exact (large bad).elim
      have mult := mul_le_mul_of_nonneg_left prevL Rpos.le
      have same : R^(j+1)*L = R*(R^j*L) := by rw [pow_succ]; ring
      rw [same]
      exact (min_le_min_right _ mult).trans (expand _ current X sub ne small)

/-- Arm growth for the variable-sized levels left by simultaneous
degree trimming. A common absolute threshold absorbs the size variation. -/
theorem arm_reaches_most_variable (G : SimpleGraph V) (pool : ℕ → Finset V)
    {start : V} (ini : start ∈ pool 0) (steps : ℕ) {ε p R L cutoff : ℝ}
    (cutPos : 0 < cutoff) (Rpos : 0 < R) (Lpos : 0 < L)
    (link : L ≤ (nextEndpoints G ({start} : Finset V) (pool 1)).card)
    (expand : ∀ i < steps+1, ∀ X ⊆ pool i, X.Nonempty →
      (X.card:ℝ) < cutoff → min (R*X.card) cutoff ≤ (nextEndpoints G X (pool (i+1))).card)
    (meets : ∀ i < steps+2, ε*((pool i).card:ℝ) ≤ cutoff)
    (retains : ∀ i < steps+1, cutoff ≤ (1-ε)*((pool (i+1)).card:ℝ))
    (regular : ∀ i < steps+2, SparsePairs.Regular G ε p (pool i) (pool (i+1)))
    (dense : ∀ i < steps+2, ε*p < SparsePairs.density G (pool i) (pool (i+1)))
    (budget : cutoff ≤ R^steps*L) :
    (((pool (steps+2) \ reached G pool start (steps+2)).card:ℝ)) <
      ε*((pool (steps+2)).card:ℝ) := by
  have large := growth_to_threshold G pool ini steps cutPos Rpos Lpos link expand
    (fun i hi => meets i (by omega)) retains (fun i hi => regular i (by omega))
    (fun i hi => dense i (by omega)) steps le_rfl
  rw [min_eq_right budget] at large
  have c : steps+1 < steps+2 := by omega
  exact unreached_lt_of_regular (regular _ c) (dense _ c)
    (reached_subset G pool ini (steps+1)) ((meets _ c).trans large)

theorem density_swap (G : SimpleGraph V) (X Y : Finset V) :
    SparsePairs.density G X Y = SparsePairs.density G Y X := by
  unfold SparsePairs.density SimpleGraph.interedges
  rw [@Rel.card_interedges_comm V G.Adj _ G.symm X Y, mul_comm ((X.card : ℝ))]

theorem regular_swap {G : SimpleGraph V} {X Y : Finset V} {ε p : ℝ}
    (reg : SparsePairs.Regular G ε p X Y) : SparsePairs.Regular G ε p Y X := by
  refine ⟨reg.1.symm,?_⟩
  intro U subU W subW largeU largeW
  rw [density_swap G U W, density_swap G Y X]
  exact reg.2 W subW U subU largeW largeU

theorem path_degree_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  let prev : Fin n := ⟨i.val-1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let next : Fin n := if h : i.val+1<n then ⟨i.val+1,h⟩ else i
  have sub : (pathGraph n).neighborFinset i ⊆ {prev,next} := by
    intro j hj
    have e := ((pathGraph n).mem_neighborFinset i j).mp hj
    rcases pathGraph_adj.mp e with up | down
    · have eq : j = next := by
        have b : i.val+1<n := up ▸ j.isLt
        rw [show next = ⟨i.val+1,b⟩ from dif_pos b]
        exact Fin.ext up.symm
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq))
    · have eq : j = prev := by
        apply Fin.ext
        change j.val = i.val-1
        omega
      exact Finset.mem_insert.mpr (.inl eq)
  have cap : ({prev,next} : Finset (Fin n)).card ≤ 2 := by
    simpa only [Finset.card_singleton] using (Finset.card_insert_le prev ({next} : Finset (Fin n)))
  exact (Finset.card_le_card sub).trans cap

/-- Prune a path of sparse regular pools together. Every vertex kept
has the required number of links into either neighboring trimmed
pool. Both directions remain regular after ordinary slicing. -/
theorem trim_path_pools (G : SimpleGraph V) (n : ℕ) (pool : Fin n → Finset V)
    {ε p d : ℝ} (eps : 0 < ε) (small : 2*ε ≤ 1/4) (hp : 0 ≤ p) (dp : 0 ≤ d)
    (room : ε*p ≤ d/4)
    (reg : ∀ ⦃i j⦄, (pathGraph n).Adj i j → SparsePairs.Regular G ε p (pool i) (pool j))
    (dense : ∀ ⦃i j⦄, (pathGraph n).Adj i j → d ≤ SparsePairs.density G (pool i) (pool j)) :
    ∃ W : Fin n → Finset V,
      (∀ i, W i ⊆ pool i ∧ (3/4:ℝ)*(pool i).card ≤ (W i).card) ∧
      ∀ ⦃i j⦄, (pathGraph n).Adj i j →
        SparsePairs.Regular G (2*ε) p (W i) (W j) ∧
        d-ε*p ≤ SparsePairs.density G (W i) (W j) ∧
        ∀ x ∈ W i, d/2*(pool j).card ≤ (nextEndpoints G {x} (W j)).card := by
  have half : ε < 1/2 := by linarith only [small]
  obtain ⟨W,retained,links⟩ := SteinerRegularTrimming.trim (pathGraph n) G pool 2 eps
    half.le dp room (by simpa only [Nat.cast_ofNat] using small) (path_degree_le_two n)
    (fun {_ _} adjacent => reg adjacent) (fun {_ _} adjacent => dense adjacent)
  have keep (i : Fin n) : (3/4:ℝ)*(pool i).card ≤ (W i).card := by
    have factor : (3/4:ℝ) ≤ 1-(2:ℕ)*ε := by
      push_cast
      linarith only [small]
    exact (mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg _)).trans (retained i).2
  have enough (i : Fin n) : (1/2:ℝ)*(pool i).card ≤ (W i).card :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 3/4) (Nat.cast_nonneg _)).trans (keep i)
  refine ⟨W,fun i => ⟨(retained i).1,keep i⟩,?_⟩
  intro i j e
  obtain ⟨r,dist⟩ := SparsePairs.slicing G eps half (le_rfl (a := (1/2:ℝ))) hp (reg e)
    (retained i).1 (retained j).1 (enough i) (enough j)
  have d0 := (abs_le.mp dist).1
  have improve := dense e
  refine ⟨?_, by linarith only [d0,improve], ?_⟩
  · have eq : ε/(1/2:ℝ) = 2*ε := by ring
    rwa [eq] at r
  · intro x hx
    have eq : nextEndpoints G {x} (W j) = SteinerRegularTrimming.links G x (W j) := by
      ext y
      simp only [mem_nextEndpoints, SteinerRegularTrimming.links, Finset.mem_filter,
        Finset.mem_singleton, exists_eq_left]
    rw [eq]
    exact links e x hx

/-- Treat the two arms as a single path whose center is their common
root. The simultaneous trimming keeps one common starting pool and
provides the degree margin in the outward direction of each arm. -/
theorem trim_arms (G : SimpleGraph V) (left right : ℕ → Finset V)
    (l r width : ℕ) {ε p d : ℝ} (eps : 0 < ε) (small : 2*ε ≤ 1/4) (hp : 0 ≤ p) (dp : 0 ≤ d)
    (room : ε*p ≤ d/4) (root : left 0 = right 0)
    (sizeL : ∀ i ≤ l, (left i).card = width) (sizeR : ∀ i ≤ r, (right i).card = width)
    (regL : ∀ i < l, SparsePairs.Regular G ε p (left i) (left (i+1)))
    (regR : ∀ i < r, SparsePairs.Regular G ε p (right i) (right (i+1)))
    (denseL : ∀ i < l, d ≤ SparsePairs.density G (left i) (left (i+1)))
    (denseR : ∀ i < r, d ≤ SparsePairs.density G (right i) (right (i+1))) :
    ∃ (L R : ℕ → Finset V), L 0 = R 0 ∧
      (∀ i ≤ l, L i ⊆ left i ∧ (3/4:ℝ)*width ≤ (L i).card) ∧
      (∀ i ≤ r, R i ⊆ right i ∧ (3/4:ℝ)*width ≤ (R i).card) ∧
      (∀ i < l, SparsePairs.Regular G (2*ε) p (L i) (L (i+1)) ∧
        d-ε*p ≤ SparsePairs.density G (L i) (L (i+1)) ∧
        ∀ x ∈ L i, d/2*width ≤ (nextEndpoints G {x} (L (i+1))).card) ∧
      (∀ i < r, SparsePairs.Regular G (2*ε) p (R i) (R (i+1)) ∧
        d-ε*p ≤ SparsePairs.density G (R i) (R (i+1)) ∧
        ∀ x ∈ R i, d/2*width ≤ (nextEndpoints G {x} (R (i+1))).card) := by
  let source (i : Fin (l+r+1)) : Finset V :=
    if i.val ≤ r then right (r-i.val) else left (i.val-r)
  have atRight (i : Fin (l+r+1)) (h : i.val ≤ r) : source i = right (r-i.val) := if_pos h
  have atLeft (i : Fin (l+r+1)) (h : r ≤ i.val) : source i = left (i.val-r) := by
    by_cases eq : i.val = r
    · rw [atRight i (by omega),eq,Nat.sub_self,← root]
    · exact if_neg (by omega)
  have forward (i j : Fin (l+r+1)) (edge : i.val+1=j.val) :
      SparsePairs.Regular G ε p (source i) (source j) ∧
        d ≤ SparsePairs.density G (source i) (source j) := by
    by_cases jr : j.val ≤ r
    · have h : r-j.val+1 = r-i.val := by omega
      rw [atRight i (by omega),atRight j jr,← h]
      have k : r-j.val < r := by omega
      exact ⟨regular_swap (regR _ k),
        (denseR _ k).trans_eq (density_swap G _ _)⟩
    · have h : i.val-r+1 = j.val-r := by omega
      rw [atLeft i (by omega),atLeft j (by omega),← h]
      have k : i.val-r < l := by have last := j.isLt; omega
      exact ⟨regL _ k,denseL _ k⟩
  have adjacent (i j : Fin (l+r+1)) (edge : (pathGraph (l+r+1)).Adj i j) :
      SparsePairs.Regular G ε p (source i) (source j) ∧
        d ≤ SparsePairs.density G (source i) (source j) := by
    rcases pathGraph_adj.mp edge with h | h
    · exact forward i j h
    · obtain ⟨reg,dense⟩ := forward j i h
      exact ⟨regular_swap reg,dense.trans_eq (density_swap G _ _)⟩
  obtain ⟨W,pruned,linked⟩ := trim_path_pools G (l+r+1) source eps small hp dp room
    (fun {i j} e => (adjacent i j e).1) (fun {i j} e => (adjacent i j e).2)
  let li (i : ℕ) : Fin (l+r+1) := ⟨r+min i l,by have h := min_le_right i l; omega⟩
  let ri (i : ℕ) : Fin (l+r+1) := ⟨r-i,by have h := Nat.sub_le r i; omega⟩
  have li_val (i : ℕ) (h : i ≤ l) : (li i).val = r+i := by simp [li,min_eq_left h]
  have ri_val (i : ℕ) : (ri i).val = r-i := rfl
  have sourceL (i : ℕ) (h : i ≤ l) : source (li i) = left i := by
    rw [atLeft (li i) (by rw [li_val i h]; omega), li_val i h]
    simp
  have sourceR (i : ℕ) (h : i ≤ r) : source (ri i) = right i := by
    rw [atRight (ri i) (by rw [ri_val]; exact Nat.sub_le _ _),ri_val]
    have eq : r-(r-i) = i := by omega
    rw [eq]
  let L (i : ℕ) := W (li i)
  let R (i : ℕ) := W (ri i)
  refine ⟨L,R,?_,?_,?_,?_,?_⟩
  · have eq : li 0 = ri 0 := by apply Fin.ext; simp [li,ri]
    change W (li 0) = W (ri 0)
    rw [eq]
  · intro i hi
    have h := pruned (li i)
    rw [sourceL i hi,sizeL i hi] at h
    exact h
  · intro i hi
    have h := pruned (ri i)
    rw [sourceR i hi,sizeR i hi] at h
    exact h
  · intro i hi
    have e : (pathGraph (l+r+1)).Adj (li i) (li (i+1)) := by
      apply pathGraph_adj.mpr (.inl ?_)
      rw [li_val i hi.le,li_val (i+1) (Nat.succ_le_of_lt hi)]
      omega
    have h := linked e
    rw [sourceL (i+1) (Nat.succ_le_of_lt hi),sizeL (i+1) (Nat.succ_le_of_lt hi)] at h
    exact h
  · intro i hi
    have e : (pathGraph (l+r+1)).Adj (ri i) (ri (i+1)) := by
      apply pathGraph_adj.mpr (.inr ?_)
      rw [ri_val,ri_val]
      omega
    have h := linked e
    rw [sourceR (i+1) (Nat.succ_le_of_lt hi),sizeR (i+1) (Nat.succ_le_of_lt hi)] at h
    exact h

/-- Use the minimum degree supplied by simultaneous trimming and an
ambient one-step expansion theorem to reach most of the final pool. -/
theorem arm_reaches_most_after_trim (G : SimpleGraph V) (arm : ℕ → Finset V)
    {start : V} (ini : start ∈ arm 0) (l w : ℕ) (lp : 2 ≤ l) (wp : 0 < w)
    {ε p gain margin : ℝ} (eps : 0 < ε) (small : ε ≤ 1/4)
    (gainPos : 0 < gain) (marginPos : 0 < margin)
    (keep : ∀ i ≤ l, (3/4:ℝ)*w ≤ (arm i).card)
    (cap : ∀ i ≤ l, (arm i).card ≤ w)
    (apart : ∀ i < l, Disjoint (arm i) (arm (i+1)))
    (reg : ∀ i < l, SparsePairs.Regular G ε p (arm i) (arm (i+1)))
    (dense : ∀ i < l, ε*p < SparsePairs.density G (arm i) (arm (i+1)))
    (links : ∀ i < l, ∀ x ∈ arm i,
      margin ≤ (nextEndpoints G {x} (arm (i+1))).card)
    (expansion : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < ε*w →
      (∀ x ∈ X, margin ≤ (nextEndpoints G {x} Y).card) →
      min (gain*X.card) (ε*w) ≤ (nextEndpoints G X Y).card)
    (budget : ε*(w:ℝ) ≤ gain^(l-2)*margin) :
    (((arm l \ reached G arm start l).card:ℝ)) < ε*((arm l).card:ℝ) := by
  let steps := l-2
  have eq : steps+2=l := by dsimp [steps]; omega
  rw [← eq]
  refine arm_reaches_most_variable (ε:=ε) (p:=p) (R:=gain) (L:=margin) (cutoff:=ε*w) G arm ini steps
    (mul_pos eps (by exact_mod_cast wp)) gainPos marginPos
    (links 0 (by omega) start ini) ?_ ?_ ?_ ?_ ?_ budget
  · intro i hi X sub ne smallX
    have il : i < l := by omega
    exact expansion X (arm (i+1)) ne ((apart i il).mono_left sub) smallX
      (fun x hx => links i il x (sub hx))
  · intro i hi
    have h : ((arm i).card:ℝ) ≤ w := by exact_mod_cast cap i (by omega)
    exact mul_le_mul_of_nonneg_left h eps.le
  · intro i hi
    have hold := keep (i+1) (by omega)
    have nonneg : 0 ≤ 1-ε := by linarith
    have multiply := mul_le_mul_of_nonneg_left hold nonneg
    have epsWidth := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg w)
    linarith only [multiply,epsWidth,Nat.cast_nonneg (α := ℝ) w]
  · exact fun i hi => reg i (by omega)
  · exact fun i hi => dense i (by omega)

/-- Lower bounds on both reached endpoint sets and on every remaining
interior pool give the ordinary slicing bound for all middle pairs. -/
theorem middle_candidates_properties (G : SimpleGraph V) (pool left right : ℕ → Finset V)
    (start : V) (l m r M : ℕ)
    (iniL : start ∈ left 0) (iniR : start ∈ right 0)
    (subL : left l ⊆ pool l) (subR : right r ⊆ pool (l+m))
    (size : ∀ i ≤ m, (pool (l+i)).card = M)
    {ε α p d : ℝ} (eps : 0 < ε) (alpha : ε < α) (half : α ≤ 1/2) (hp : 0 ≤ p)
    (endL : α*(M:ℝ) ≤ (reached G left start l).card)
    (endR : α*(M:ℝ) ≤ (reached G right start r).card)
    (room : α*(M:ℝ) + (reserved left right l r).card ≤ M)
    (reg : ∀ i < m, SparsePairs.Regular G ε p (pool (l+i)) (pool (l+(i+1))))
    (dense : ∀ i < m, d ≤ SparsePairs.density G (pool (l+i)) (pool (l+(i+1)))) :
    let W := middleCandidates G pool left right start l m r
    (∀ i, W i ⊆ pool (l+i.val) ∧ α*(M:ℝ) ≤ (W i).card) ∧
    ∀ ⦃i j⦄, (pathGraph (m+1)).Adj i j →
      SparsePairs.Regular G (ε/α) p (W i) (W j) ∧ d-ε*p ≤ SparsePairs.density G (W i) (W j) := by
  let W := middleCandidates G pool left right start l m r
  have fit (i : Fin (m+1)) : W i ⊆ pool (l+i.val) ∧ α*(M:ℝ) ≤ (W i).card := by
    by_cases zero : i.val = 0
    · have eqW : W i = reached G left start l := if_pos zero
      rw [eqW,zero,Nat.add_zero]
      exact ⟨(reached_subset G left iniL l).trans subL,endL⟩
    · by_cases tail : i.val = m
      · have eqW : W i = reached G right start r := by
          change (if i.val=0 then _ else if i.val=m then _ else _) = _
          rw [if_neg zero,if_pos tail]
        rw [eqW,tail]
        exact ⟨(reached_subset G right iniR r).trans subR,endR⟩
      · simp only [W,middleCandidates,if_neg zero,if_neg tail]
        refine ⟨Finset.sdiff_subset,?_⟩
        have leftOver : ((pool (l+i.val)).card:ℝ) ≤
            ((pool (l+i.val) \ reserved left right l r).card:ℝ) + (reserved left right l r).card := by
          exact_mod_cast Finset.card_le_card_sdiff_add_card (s:=pool (l+i.val))
            (t:=reserved left right l r)
        rw [size i.val (Nat.le_of_lt_succ i.isLt)] at leftOver
        linarith only [room,leftOver]
  have next (i j : Fin (m+1)) (h : i.val+1=j.val) :
      SparsePairs.Regular G (ε/α) p (W i) (W j) ∧ d-ε*p ≤ SparsePairs.density G (W i) (W j) := by
    have il : i.val<m := by have hi := j.isLt; omega
    have raw := reg i.val il
    have base := dense i.val il
    rw [h] at raw base
    have ample (z : Fin (m+1)) : α*((pool (l+z.val)).card:ℝ) ≤ (W z).card := by
      rw [size z.val (Nat.le_of_lt_succ z.isLt)]
      exact (fit z).2
    obtain ⟨regular, close⟩ := SparsePairs.slicing G eps alpha half hp raw
      (fit i).1 (fit j).1 (ample i) (ample j)
    exact ⟨regular,by have lower := (abs_le.mp close).1; linarith only [base,lower]⟩
  refine ⟨fit,?_⟩
  intro i j edge
  rcases pathGraph_adj.mp edge with h | h
  · exact next i j h
  · obtain ⟨r,dense⟩ := next j i h
    exact ⟨regular_swap r,dense.trans_eq (density_swap G _ _)⟩

/-- Lower density and regularity for every pair of consecutive
pools around a cycle, in either direction. -/
def CyclicRegular (G : SimpleGraph V) (pool : ℕ → Finset V) (n : ℕ) (ε p d : ℝ) : Prop :=
  ∀ ⦃i j : Fin n⦄, (cycleGraph n).Adj i j →
    SparsePairs.Regular G ε p (pool i.val) (pool j.val) ∧
    d ≤ SparsePairs.density G (pool i.val) (pool j.val)

private theorem consecutive {n : ℕ} {u v : Fin n} (h : u.val+1=v.val) :
    (cycleGraph n).Adj u v := by
  apply cycleGraph_adj'.mpr (.inr ?_)
  rw [Fin.coe_sub_iff_le.mpr (show u ≤ v from by change u.val ≤ v.val; omega)]
  omega

private theorem wrap_edge {n : ℕ} {u v : Fin n} (h : u.val+1=n) (hz : v.val=0)
    (n2 : 2 ≤ n) : (cycleGraph n).Adj u v := by
  apply cycleGraph_adj'.mpr (.inr ?_)
  rw [Fin.coe_sub_iff_lt.mpr (show v < u from by change v.val<u.val; omega)]
  omega

set_option maxHeartbeats 1000000 in
/-- The deterministic long-cycle construction. From the input regular
pairs it reserves and trims both arms, reaches most of their endpoint
pools, proves regularity of the remaining middle pools, and stitches a copy
provided by the middle-path embedding oracle. -/
theorem long_cycle_from_middle_oracle (G : SimpleGraph V) (pool : ℕ → Finset V)
    (l m M w : ℕ) (lp : 2 ≤ l) (mp : 0 < m) (wp : 0 < w)
    (size : ∀ i < l+m+l, (pool i).card = M)
    {ε p d α β gain : ℝ}
    (eps : 0 < ε) (hp : 0 ≤ p) (alpha : ε < α) (alphaHalf : α ≤ 1/2)
    (beta : ε < β) (betaHalf : β ≤ 1/2)
    (sliceSize : α*(M:ℝ) ≤ w)
    (reserveSize : (l+l+1)*w ≤ M)
    (small : 2*(ε/α) ≤ 1/4) (densePos : 0 < d-ε*p)
    (trimRoom : (ε/α)*p ≤ (d-ε*p)/4)
    (gainPos : 0 < gain)
    (growth : 2*(ε/α)*(w:ℝ) ≤ gain^(l-2)*((d-ε*p)/2*w))
    (endRoom : β*(M:ℝ) ≤ (1-2*(ε/α))*((3/4:ℝ)*w))
    (midRoom : β*(M:ℝ) + ((l+l+1)*w:ℕ) ≤ M)
    (regular : CyclicRegular G pool (l+m+l) ε p d)
    (expand : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < 2*(ε/α)*w →
      (∀ x ∈ X, (d-ε*p)/2*w ≤ (nextEndpoints G {x} Y).card) →
      min (gain*X.card) (2*(ε/α)*w) ≤ (nextEndpoints G X Y).card)
    (middleOracle : ∀ W : Fin (m+1) → Finset V,
      (∀ i, W i ⊆ pool (l+i.val) ∧ β*(M:ℝ) ≤ (W i).card) →
      (∀ ⦃i j⦄, (pathGraph (m+1)).Adj i j →
        SparsePairs.Regular G (ε/β) p (W i) (W j) ∧ d-ε*p ≤ SparsePairs.density G (W i) (W j)) →
      ∃ f : (pathGraph (m+1)).Copy G, ∀ i, f i ∈ W i) :
    ∃ f : (cycleGraph (l+m+l)).Copy G, ∀ i, f i ∈ pool i.val := by
  obtain ⟨res⟩ := reserve_disjoint_arms pool l m l M w mp (by omega) size reserveSize
  let n := l+m+l
  let e := ε/α
  let τ := 2*e
  let d₁ := d-ε*p
  let margin := d₁/2*w
  have ePos : 0 < e := div_pos eps (eps.trans alpha)
  have tauPos : 0 < τ := mul_pos (by norm_num) ePos
  have marginPos : 0 < margin :=
    mul_pos (div_pos densePos (by norm_num)) (by exact_mod_cast wp)
  have sliced (i j : Fin n) (edge : (cycleGraph n).Adj i j) {X Y : Finset V}
      (sx : X ⊆ pool i.val) (sy : Y ⊆ pool j.val) (wx : X.card = w) (wy : Y.card = w) :
      SparsePairs.Regular G e p X Y ∧ d₁ ≤ SparsePairs.density G X Y := by
    obtain ⟨raw,bound⟩ := regular edge
    have ax : α*((pool i.val).card:ℝ) ≤ X.card := by rwa [size _ i.isLt,wx]
    have ay : α*((pool j.val).card:ℝ) ≤ Y.card := by rwa [size _ j.isLt,wy]
    obtain ⟨reg,close⟩ := SparsePairs.slicing G eps alpha alphaHalf hp raw sx sy ax ay
    have lo := (abs_le.mp close).1
    refine ⟨reg,?_⟩
    change d-ε*p ≤ SparsePairs.density G X Y
    linarith only [bound,lo]
  have fitLeft (i : ℕ) (hi : i<l) :
      SparsePairs.Regular G e p (res.left i) (res.left (i+1)) ∧
      d₁ ≤ SparsePairs.density G (res.left i) (res.left (i+1)) := by
    let a : Fin n := ⟨i,by dsimp [n]; omega⟩
    let b : Fin n := ⟨i+1,by dsimp [n]; omega⟩
    exact sliced a b (consecutive rfl) (res.left_fits i hi.le) (res.left_fits (i+1) (by omega))
      (res.left_size i hi.le) (res.left_size (i+1) (by omega))
  let ri (i : ℕ) := if i=0 then 0 else n-i
  have riBound (i : ℕ) (hi : i ≤ l) : ri i < n := by
    by_cases zero : i=0
    · simp [ri,zero,n]; omega
    · dsimp [ri]
      rw [if_neg zero]
      dsimp [n]
      omega
  have rightSub (i : ℕ) (hi : i≤l) : res.right i ⊆ pool (ri i) := by
    by_cases zero : i=0
    · simpa only [zero,ri,if_pos rfl,← res.root] using res.left_fits 0 (Nat.zero_le _)
    · rw [show ri i = n-i from if_neg zero]
      exact res.right_fits i hi (Nat.pos_of_ne_zero zero)
  have fitRight (i : ℕ) (hi : i<l) :
      SparsePairs.Regular G e p (res.right i) (res.right (i+1)) ∧
      d₁ ≤ SparsePairs.density G (res.right i) (res.right (i+1)) := by
    let a : Fin n := ⟨ri i,riBound i hi.le⟩
    let b : Fin n := ⟨ri (i+1),riBound (i+1) (by omega)⟩
    have edge : (cycleGraph n).Adj a b := by
      by_cases zero : i=0
      · apply SimpleGraph.Adj.symm
        apply wrap_edge
        · change ri (i+1)+1=n
          rw [show ri (i+1) = n-(i+1) from if_neg (Nat.succ_ne_zero i),zero]
          dsimp [n]
          omega
        · exact if_pos zero
        · dsimp [n]; omega
      · apply SimpleGraph.Adj.symm
        apply consecutive
        change ri (i+1)+1 = ri i
        rw [show ri (i+1)=n-(i+1) from if_neg (Nat.succ_ne_zero i),show ri i=n-i from if_neg zero]
        dsimp [n]
        omega
    exact sliced a b edge (rightSub i hi.le) (rightSub (i+1) (by omega))
      (res.right_size i hi.le) (res.right_size (i+1) (by omega))
  obtain ⟨L,R,root,hL,hR,linkL,linkR⟩ := trim_arms G res.left res.right l l w ePos
    small hp densePos.le trimRoom res.root res.left_size res.right_size
    (fun i hi => (fitLeft i hi).1) (fun i hi => (fitRight i hi).1)
    (fun i hi => (fitLeft i hi).2) (fun i hi => (fitRight i hi).2)
  have startPos : 0 < (L 0).card := by
    have pos : 0 < (3/4:ℝ)*w := mul_pos (by norm_num) (by exact_mod_cast wp)
    exact_mod_cast pos.trans_le (hL 0 (Nat.zero_le _)).2
  obtain ⟨x,iniL⟩ := Finset.card_pos.mp startPos
  have iniR : x ∈ R 0 := root ▸ iniL
  have apartL (i : ℕ) (hi : i≤l) (j : ℕ) (hj : j≤l) (ne : i≠j) : Disjoint (L i) (L j) :=
    (res.apart_left i hi j hj ne).mono (hL i hi).1 (hL j hj).1
  have apartR (i : ℕ) (hi : i≤l) (j : ℕ) (hj : j≤l) (ne : i≠j) : Disjoint (R i) (R j) :=
    (res.apart_right i hi j hj ne).mono (hR i hi).1 (hR j hj).1
  have apartLR (i : ℕ) (hi : i≤l) (j : ℕ) (hj : j≤l) (pos : 0<j) : Disjoint (L i) (R j) :=
    (res.apart_across i hi j hj pos).mono (hL i hi).1 (hR j hj).1
  have reachedEnough (before arm : ℕ → Finset V) (ini : x ∈ arm 0)
      (pruned : ∀ i ≤ l, arm i ⊆ before i ∧ (3/4:ℝ)*w ≤ (arm i).card)
      (bs : ∀ i ≤ l, (before i).card = w)
      (apart : ∀ i ≤ l, ∀ j ≤ l, i ≠ j → Disjoint (arm i) (arm j))
      (edges : ∀ i < l, SparsePairs.Regular G τ p (arm i) (arm (i+1)) ∧
        d₁-e*p ≤ SparsePairs.density G (arm i) (arm (i+1)) ∧
        ∀ x ∈ arm i, margin ≤ (nextEndpoints G {x} (arm (i+1))).card) :
      β*(M:ℝ) ≤ (reached G arm x l).card := by
    have cap (i : ℕ) (hi : i≤l) : (arm i).card ≤ w := by
      rw [← bs i hi]
      exact Finset.card_le_card (pruned i hi).1
    have density_margin : τ*p < d₁-e*p := by
      change 2*(ε/α)*p < (d-ε*p)-(ε/α)*p
      linarith only [densePos,trimRoom]
    have lost := arm_reaches_most_after_trim G arm ini l w lp wp tauPos small gainPos marginPos
      (fun i hi => (pruned i hi).2) cap (fun i hi => apart i hi.le (i+1) (by omega) (by omega))
      (fun i hi => (edges i hi).1) (fun i hi => density_margin.trans_le (edges i hi).2.1)
      (fun i hi => (edges i hi).2.2) expand growth
    have cardSplit : (((arm l \ reached G arm x l).card:ℝ))+(reached G arm x l).card =
        (arm l).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (reached_subset G arm ini l)
    have nonneg : 0 ≤ 1-τ := by dsimp [τ,e]; linarith only [small]
    have lower := mul_le_mul_of_nonneg_left (pruned l le_rfl).2 nonneg
    linarith only [lost,cardSplit,lower,endRoom]
  have endL := reachedEnough res.left L iniL hL res.left_size apartL linkL
  have endR := reachedEnough res.right R iniR hR res.right_size apartR linkR
  have resSub : reserved L R l l ⊆ reserved res.left res.right l l := by
    apply Finset.union_subset_union
    · apply Finset.biUnion_subset.mpr
      intro i hi
      exact (hL i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1.trans
        (Finset.subset_biUnion_of_mem res.left hi)
    · apply Finset.biUnion_subset.mpr
      intro i hi
      exact (hR i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1.trans
        (Finset.subset_biUnion_of_mem res.right hi)
  have cost : ((reserved L R l l).card:ℝ) ≤ ((l+l+1)*w:ℕ) := by
    exact_mod_cast (Finset.card_le_card resSub).trans res.reserved_bound
  have mReg (i : ℕ) (hi : i<m) :
      SparsePairs.Regular G ε p (pool (l+i)) (pool (l+(i+1))) ∧
      d ≤ SparsePairs.density G (pool (l+i)) (pool (l+(i+1))) := by
    let a : Fin n := ⟨l+i,by dsimp [n]; omega⟩
    let b : Fin n := ⟨l+(i+1),by dsimp [n]; omega⟩
    exact regular (consecutive (u:=a) (v:=b) (by change l+i+1=l+(i+1); omega))
  have subL : L l ⊆ pool l := (hL l le_rfl).1.trans (res.left_fits l le_rfl)
  have subR : R l ⊆ pool (l+m) := by
    have h := (hR l le_rfl).1.trans (res.right_fits l le_rfl (by omega))
    simpa using h
  have mid := middle_candidates_properties G pool L R x l m l M iniL iniR subL subR
    (fun i hi => size (l+i) (by omega)) eps beta betaHalf hp endL endR
    (by linarith only [cost,midRoom]) (fun i hi => (mReg i hi).1) (fun i hi => (mReg i hi).2)
  obtain ⟨f,fit⟩ := middleOracle (middleCandidates G pool L R x l m l) mid.1 mid.2
  exact stitch_reachable_arms G pool L R x l m l (by omega) mp (by omega) iniL iniR
    (fun i hi => (hL i hi).1.trans (res.left_fits i hi))
    (fun i hi pos => (hR i hi).1.trans (res.right_fits i hi pos)) apartL apartR apartLR f fit

end SteinerCycleArms
