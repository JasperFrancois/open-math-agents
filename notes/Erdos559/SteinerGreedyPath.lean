import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic

/-!
# Greedy path embedding in disjoint candidate banks

Each placement in a later bank certifies that all earlier-bank
candidates are already occupied. A bound leaving the last bank empty
therefore allows the placement to continue through the entire path.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerGreedyPath

variable {V : Type*} {t k : ℕ}

noncomputable def prefixVertices (t r : ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun i => i.val < r

@[simp] theorem mem_prefixVertices {r : ℕ} {i : Fin t} :
    i ∈ prefixVertices t r ↔ i.val < r := by simp [prefixVertices]

def predecessor (i : Fin t) : Fin t :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

noncomputable def neighbors (R : SimpleGraph V) (x : V) (S : Finset V) : Finset V :=
  S.filter (R.Adj x)

structure State (R : SimpleGraph V) (pool : Fin t → Fin (k+1) → Finset V) (r : ℕ) where
  place : Fin t → V
  bank : Fin t → Fin (k+1)
  injective : Set.InjOn place (prefixVertices t r : Set (Fin t))
  located : ∀ i ∈ prefixVertices t r, place i ∈ pool i (bank i)
  firstBank : ∀ i ∈ prefixVertices t r, i.val = 0 → bank i = 0
  edges : ∀ i ∈ prefixVertices t r, 0 < i.val → R.Adj (place (predecessor i)) (place i)
  exhausted : ∀ i ∈ prefixVertices t r, 0 < i.val → ∀ b < bank i,
    neighbors R (place (predecessor i)) (pool i b) ⊆ (prefixVertices t r).image place

namespace State
variable {R : SimpleGraph V} {pool : Fin t → Fin (k+1) → Finset V} {r : ℕ}

noncomputable def used (s : State R pool r) (b : Fin (k+1)) : Finset V :=
  ((prefixVertices t r).filter fun i => s.bank i = b).image s.place

theorem used_subset (s : State R pool r) (b : Fin (k+1)) :
    s.used b ⊆ (prefixVertices t r).image s.place :=
  Finset.image_mono _ (Finset.filter_subset ..)

theorem used_of_pool (s : State R pool r) (zones : Fin (k+1) → Finset V)
    (apart : Pairwise fun b c => Disjoint (zones b) (zones c))
    (sub : ∀ i b, pool i b ⊆ zones b) {i : Fin t} {b : Fin (k+1)} {v : V}
    (hv : v ∈ pool i b) (old : v ∈ (prefixVertices t r).image s.place) :
    v ∈ s.used b := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp old
  have eq : s.bank j = b := by
    by_contra ne
    exact (Finset.disjoint_left.mp (apart ne))
      (sub j (s.bank j) (s.located j hj)) (sub i b hv)
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,eq⟩)

theorem exhausted_in_bank (s : State R pool r) (zones : Fin (k+1) → Finset V)
    (apart : Pairwise fun b c => Disjoint (zones b) (zones c))
    (sub : ∀ i b, pool i b ⊆ zones b)
    {i : Fin t} (hi : i ∈ prefixVertices t r) (pos : 0 < i.val)
    {b : Fin (k+1)} (lt : b < s.bank i) :
    neighbors R (s.place (predecessor i)) (pool i b) ⊆ s.used b := by
  intro x hx
  exact used_of_pool s zones apart sub (Finset.mem_filter.mp hx).1
    (s.exhausted i hi pos b lt hx)

theorem empty [Nonempty V] : Nonempty (State R pool 0) := by
  have emptyPre : prefixVertices t 0 = ∅ := by ext i; simp
  refine ⟨⟨fun _ => Classical.choice inferInstance,fun _ => 0,?_ ,?_ ,?_ ,?_ ,?_⟩⟩
  · simp [emptyPre,Set.InjOn]
  all_goals simp [emptyPre]

end State

set_option maxHeartbeats 850000 in
theorem advance {R : SimpleGraph V} {pool : Fin t → Fin (k+1) → Finset V} {r : ℕ}
    (s : State R pool r) (room : r < t)
    (zones : Fin (k+1) → Finset V)
    (apart : Pairwise fun b c => Disjoint (zones b) (zones c))
    (sub : ∀ i b, pool i b ⊆ zones b)
    (start : ∀ i : Fin t, i.val = 0 → (pool i 0).Nonempty)
    (supply : ∀ i : Fin t, 0 < i.val → ∀ b c, ∀ x ∈ pool (predecessor i) c,
      (neighbors R x (pool i b)).Nonempty)
    (lastEmpty : s.used (Fin.last k) = ∅) :
    Nonempty (State R pool (r+1)) := by
  let i : Fin t := ⟨r,room⟩
  let P := prefixVertices t r
  let candidates (b : Fin (k+1)) :=
    if 0 < i.val then neighbors R (s.place (predecessor i)) (pool i b) else pool i b
  let available : Finset (Fin (k+1)) :=
    Finset.univ.filter fun b => (candidates b \ P.image s.place).Nonempty
  have oldPred (h : 0 < i.val) : predecessor i ∈ P := by
    apply mem_prefixVertices.mpr
    change r-1 < r
    change 0<r at h
    omega
  have candSub (b : Fin (k+1)) : candidates b ⊆ pool i b := by
    by_cases h : 0 < i.val
    · have eq : candidates b = neighbors R (s.place (predecessor i)) (pool i b) := if_pos h
      rw [eq]
      intro z hz
      exact (Finset.mem_filter.mp hz).1
    · simp [candidates,h]
  have zeroAvailable (zero : i.val = 0) : 0 ∈ available := by
    have notPos : ¬ 0 < i.val := by omega
    obtain ⟨x,hx⟩ := start i zero
    have P0 : P = ∅ := by
      ext j
      have hr : r = 0 := zero
      simp [P,hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,by simpa [candidates,notPos,P0] using hx⟩
  have any : available.Nonempty := by
    by_cases h : 0 < i.val
    · obtain ⟨x,hx⟩ := supply i h (Fin.last k) (s.bank (predecessor i)) _
        (s.located _ (oldPred h))
      have hxC : x ∈ candidates (Fin.last k) := by simpa only [candidates,if_pos h] using hx
      have fresh : x ∉ P.image s.place := by
        intro already
        have used := State.used_of_pool s zones apart sub (candSub _ hxC) already
        rw [lastEmpty] at used
        exact Finset.notMem_empty _ used
      exact ⟨Fin.last k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_sdiff.mpr ⟨hxC,fresh⟩⟩⟩
    · exact ⟨0, zeroAvailable (Nat.eq_zero_of_not_pos h)⟩
  let b := available.min' any
  have bAvailable : b ∈ available := Finset.min'_mem available any
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp bAvailable).2
  obtain ⟨candidate,fresh⟩ := Finset.mem_sdiff.mp hx
  have earlier (c : Fin (k+1)) (lt : c < b) : candidates c ⊆ P.image s.place := by
    intro y hy
    by_contra away
    have mem : c ∈ available :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Finset.mem_sdiff.mpr ⟨hy,away⟩⟩
    exact (not_le_of_gt lt) (Finset.min'_le _ _ mem)
  have oldnot (j : Fin t) (hj : j ∈ P) : j ≠ i := by
    intro eq
    subst j
    have m := mem_prefixVertices.mp hj
    exact (Nat.lt_irrefl r m)
  let f := Function.update s.place i x
  let bank := Function.update s.bank i b
  have oldPlace (j : Fin t) (hj : j ∈ P) : f j = s.place j :=
    Function.update_of_ne (oldnot j hj) ..
  have oldBank (j : Fin t) (hj : j ∈ P) : bank j = s.bank j :=
    Function.update_of_ne (oldnot j hj) ..
  have newPlace : f i = x := Function.update_self ..
  have newBank : bank i = b := Function.update_self ..
  have split (j : Fin t) (hj : j ∈ prefixVertices t (r+1)) : j ∈ P ∨ j = i := by
    have m := mem_prefixVertices.mp hj
    by_cases old : j.val < r
    · exact Or.inl (mem_prefixVertices.mpr old)
    · exact Or.inr (Fin.ext (by change j.val = r; omega))
  have liftOld (j : Fin t) (hj : j ∈ P) : j ∈ prefixVertices t (r+1) :=
    mem_prefixVertices.mpr ((mem_prefixVertices.mp hj).trans (Nat.lt_succ_self _))
  have images : P.image s.place ⊆ (prefixVertices t (r+1)).image f := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨j,liftOld j hj,oldPlace j hj⟩
  have earlierPred (j : Fin t) (hj : j ∈ P) : predecessor j ∈ P := by
    apply mem_prefixVertices.mpr
    have m := mem_prefixVertices.mp hj
    change j.val-1 < r
    omega
  refine ⟨⟨f,bank,?_ ,?_ ,?_ ,?_ ,?_⟩⟩
  · intro j hj l hl same
    rcases split j hj with oj | rfl <;> rcases split l hl with ol | rfl
    · exact s.injective oj ol (by simpa only [oldPlace j oj,oldPlace l ol] using same)
    · rw [oldPlace j oj,newPlace] at same
      exact (fresh (Finset.mem_image.mpr ⟨j,oj,same⟩)).elim
    · rw [newPlace,oldPlace l ol] at same
      exact (fresh (Finset.mem_image.mpr ⟨l,ol,same.symm⟩)).elim
    · rfl
  · intro j hj
    rcases split j hj with old | rfl
    · simpa only [oldPlace j old,oldBank j old] using s.located j old
    · rw [newPlace,newBank]
      exact candSub b candidate
  · intro j hj zero
    rcases split j hj with old | rfl
    · rw [oldBank j old]
      exact s.firstBank j old zero
    · rw [newBank]
      have le : b ≤ 0 := Finset.min'_le _ _ (zeroAvailable zero)
      exact Fin.ext (by have bound : b.val ≤ (0 : Fin (k+1)).val := le; simpa using bound)
  · intro j hj pos
    rcases split j hj with old | rfl
    · simpa only [oldPlace (predecessor j) (earlierPred j old),oldPlace j old] using s.edges j old pos
    · rw [oldPlace (predecessor i) (oldPred pos),newPlace]
      have near : x ∈ neighbors R (s.place (predecessor i)) (pool i b) := by
        simpa only [candidates,if_pos pos] using candidate
      exact (Finset.mem_filter.mp near).2
  · intro j hj pos c lt
    rcases split j hj with old | rfl
    · rw [oldBank j old] at lt
      rw [oldPlace (predecessor j) (earlierPred j old)]
      exact (s.exhausted j old pos c lt).trans images
    · rw [newBank] at lt
      rw [oldPlace (predecessor i) (oldPred pos)]
      have eq : candidates c = neighbors R (s.place (predecessor i)) (pool i c) := if_pos pos
      exact (eq ▸ earlier c lt).trans images

/-- At every legal prefix the final bank is empty. The resulting copy
uses one candidate from a specified bank at each vertex of the path. -/
theorem contained_of_last_empty [Nonempty V] (R : SimpleGraph V)
    (pool : Fin t → Fin (k+1) → Finset V) (zones : Fin (k+1) → Finset V)
    (apart : Pairwise fun b c => Disjoint (zones b) (zones c))
    (sub : ∀ i b, pool i b ⊆ zones b)
    (start : ∀ i : Fin t, i.val = 0 → (pool i 0).Nonempty)
    (supply : ∀ i : Fin t, 0 < i.val → ∀ b c, ∀ x ∈ pool (predecessor i) c,
      (neighbors R x (pool i b)).Nonempty)
    (lastEmpty : ∀ r < t, ∀ s : State R pool r, s.used (Fin.last k) = ∅) :
    ∃ (f : (pathGraph t).Copy R) (mark : Fin t → Fin (k+1)),
      ∀ i, f i ∈ pool i (mark i) := by
  have build : ∀ r ≤ t, Nonempty (State R pool r) := by
    intro r
    induction r with
    | zero => intro _; exact State.empty
    | succ r ih =>
      intro fits
      have rt : r < t := by omega
      obtain ⟨s⟩ := ih rt.le
      exact advance s rt zones apart sub start supply (lastEmpty r rt s)
  obtain ⟨s⟩ := build t le_rfl
  have full (i : Fin t) : i ∈ prefixVertices t t := mem_prefixVertices.mpr i.isLt
  have step (i j : Fin t) (h : i.val+1=j.val) : R.Adj (s.place i) (s.place j) := by
    have pos : 0<j.val := by omega
    have eq : predecessor j = i := Fin.ext (by change j.val-1 = i.val; omega)
    rw [← eq]
    exact s.edges j (full j) pos
  let hom : pathGraph t →g R :=
    ⟨s.place,fun {i j} e => (pathGraph_adj.mp e).elim (step i j) (fun h => (step j i h).symm)⟩
  have inj : Function.Injective hom :=
    fun i j eq => s.injective (full i) (full j) eq
  exact ⟨hom.toCopy inj,s.bank,fun i => s.located i (full i)⟩

/-- The nonterminal vertices of a path. Successive paths share their
endpoints, so only these half-open images must be disjoint. -/
def halfOpen {n : ℕ} (f : Fin (n+1) → V) : Set V :=
  Set.range fun i : Fin n => f i.castSucc

private theorem path_step {R : SimpleGraph V} {n : ℕ} (f : (pathGraph n).Copy R)
    {i j : Fin n} (succ : i.val+1 = j.val) : R.Adj (f i) (f j) :=
  f.toHom.map_adj (pathGraph_adj.mpr (.inl succ))

set_option maxHeartbeats 850000 in
/-- Glue two arms and the middle path around their shared endpoints.
The three local copies can come from independent embedding arguments. -/
theorem stitch_cycle (R : SimpleGraph V) (l m r : ℕ) (lp : 0<l) (mp : 0<m) (rp : 0<r)
    (L : (pathGraph (l+1)).Copy R) (M : (pathGraph (m+1)).Copy R)
    (A : (pathGraph (r+1)).Copy R)
    (joinL : L (Fin.last l) = M 0) (joinM : M (Fin.last m) = A 0)
    (joinA : A (Fin.last r) = L 0)
    (apartLM : Disjoint (halfOpen L) (halfOpen M))
    (apartLA : Disjoint (halfOpen L) (halfOpen A))
    (apartMA : Disjoint (halfOpen M) (halfOpen A))
    (pool : Fin (l+m+r) → Set V)
    (fitL : ∀ i, ∀ h : i.val < l, L ⟨i.val,by omega⟩ ∈ pool i)
    (fitM : ∀ i, l ≤ i.val → ∀ h : i.val < l+m, M ⟨i.val-l,by omega⟩ ∈ pool i)
    (fitA : ∀ i, l+m ≤ i.val → A ⟨i.val-(l+m),by have hi := i.isLt; omega⟩ ∈ pool i) :
    ∃ f : (cycleGraph (l+m+r)).Copy R, ∀ i, f i ∈ pool i := by
  let f (i : Fin (l+m+r)) : V :=
    if hl : i.val<l then L ⟨i.val,by omega⟩
    else if hm : i.val<l+m then M ⟨i.val-l,by omega⟩
    else A ⟨i.val-(l+m),by have hi := i.isLt; omega⟩
  have atL (i : Fin (l+m+r)) (h : i.val<l) : f i = L ⟨i.val,by omega⟩ := dif_pos h
  have atM (i : Fin (l+m+r)) (lo : l≤ i.val) (hi : i.val<l+m) :
      f i = M ⟨i.val-l,by omega⟩ := by simp only [f,dif_neg (Nat.not_lt.mpr lo),dif_pos hi]
  have atA (i : Fin (l+m+r)) (h : l+m≤ i.val) :
      f i = A ⟨i.val-(l+m),by have hi := i.isLt; omega⟩ := by
    have nl : ¬ i.val<l := by omega
    simp only [f,dif_neg nl,dif_neg (Nat.not_lt.mpr h)]
  have memL (i : Fin (l+m+r)) (h : i.val<l) : f i ∈ halfOpen L :=
    ⟨⟨i.val,h⟩,(atL i h).symm⟩
  have memM (i : Fin (l+m+r)) (lo : l≤ i.val) (hi : i.val<l+m) : f i ∈ halfOpen M :=
    ⟨⟨i.val-l,by omega⟩,(atM i lo hi).symm⟩
  have memA (i : Fin (l+m+r)) (h : l+m≤ i.val) : f i ∈ halfOpen A :=
    ⟨⟨i.val-(l+m),by have hi := i.isLt; omega⟩,(atA i h).symm⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_cases il : i.val<l <;> by_cases jl : j.val<l
    · rw [atL i il,atL j jl] at eq
      have same := congrArg (fun q : Fin (l+1) => q.val) (L.injective eq)
      exact Fin.ext same
    · by_cases jm : j.val<l+m
      · exact (Set.disjoint_left.mp apartLM (memL i il) (eq.symm ▸ memM j (by omega) jm)).elim
      · exact (Set.disjoint_left.mp apartLA (memL i il) (eq.symm ▸ memA j (by omega))).elim
    · by_cases im : i.val<l+m
      · exact (Set.disjoint_left.mp apartLM (memL j jl) (eq ▸ memM i (by omega) im)).elim
      · exact (Set.disjoint_left.mp apartLA (memL j jl) (eq ▸ memA i (by omega))).elim
    · by_cases im : i.val<l+m <;> by_cases jm : j.val<l+m
      · rw [atM i (by omega) im,atM j (by omega) jm] at eq
        have same := congrArg (fun q : Fin (m+1) => q.val) (M.injective eq)
        change i.val-l = j.val-l at same
        apply Fin.ext
        omega
      · exact (Set.disjoint_left.mp apartMA (memM i (by omega) im) (eq.symm ▸ memA j (by omega))).elim
      · exact (Set.disjoint_left.mp apartMA (memM j (by omega) jm) (eq ▸ memA i (by omega))).elim
      · rw [atA i (by omega),atA j (by omega)] at eq
        have same := congrArg (fun q : Fin (r+1) => q.val) (A.injective eq)
        change i.val-(l+m) = j.val-(l+m) at same
        apply Fin.ext
        omega
  have advance (i j : Fin (l+m+r)) (succ : i.val+1=j.val) : R.Adj (f i) (f j) := by
    by_cases il : i.val<l
    · rw [atL i il]
      by_cases jl : j.val<l
      · rw [atL j jl]
        exact path_step L succ
      · rw [atM j (by omega) (by omega)]
        have z : (⟨j.val-l,by omega⟩ : Fin (m+1)) = 0 := Fin.ext (by
          change j.val-l=0
          omega)
        rw [z, ← joinL]
        exact path_step L (by change i.val+1=l; omega)
    · by_cases im : i.val<l+m
      · rw [atM i (by omega) im]
        by_cases jm : j.val<l+m
        · rw [atM j (by omega) jm]
          exact path_step M (by change i.val-l+1=j.val-l; omega)
        · rw [atA j (by omega)]
          have z : (⟨j.val-(l+m),by omega⟩ : Fin (r+1)) = 0 := Fin.ext (by
            change j.val-(l+m)=0
            omega)
          rw [z, ← joinM]
          exact path_step M (by change i.val-l+1=m; omega)
      · rw [atA i (by omega),atA j (by omega)]
        exact path_step A (by change i.val-(l+m)+1=j.val-(l+m); omega)
  have wrap (i j : Fin (l+m+r)) (last : i.val+1=l+m+r) (zero : j.val=0) :
      R.Adj (f i) (f j) := by
    rw [atA i (by omega),atL j (by omega)]
    have z : (⟨j.val,by omega⟩ : Fin (l+1)) = 0 := Fin.ext zero
    rw [z, ← joinA]
    exact path_step A (by change i.val-(l+m)+1=r; omega)
  have forward (i j : Fin (l+m+r)) (lt : i.val<j.val)
      (e : (cycleGraph (l+m+r)).Adj i j) : R.Adj (f i) (f j) := by
    rcases cycleGraph_adj'.mp e with across | next
    · rw [Fin.coe_sub_iff_lt.mpr lt] at across
      have jlt := j.isLt
      exact (wrap j i (by omega) (by omega)).symm
    · rw [Fin.coe_sub_iff_le.mpr lt.le] at next
      exact advance i j (by omega)
  let hom : cycleGraph (l+m+r) →g R :=
    ⟨f,fun {i j} edge => by
      by_cases lt : i.val<j.val
      · exact forward i j lt edge
      · have ne : i.val≠j.val := fun eq => edge.ne (Fin.ext eq)
        exact (forward j i (by omega) edge.symm).symm⟩
  refine ⟨hom.toCopy inj,fun i => ?_⟩
  change f i ∈ pool i
  by_cases il : i.val<l
  · rw [atL i il]
    exact fitL i il
  · by_cases im : i.val<l+m
    · rw [atM i (by omega) im]
      exact fitM i (by omega) im
    · rw [atA i (by omega)]
      exact fitA i (by omega)

end SteinerGreedyPath
