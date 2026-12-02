import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Rooting a Mathlib tree by graph distance

Every non-root vertex has exactly one neighbour one step closer to the
root. The uniqueness of tree paths identifies that neighbour from a
shortest walk. Graph distance gives the rank and its parity the two sides.
-/

open SimpleGraph

namespace SteinerTreeRoot
variable {A : Type*}

private theorem uniquePrevious (T : SimpleGraph A) (tree : T.IsTree) (r : A)
    {x : A} (nonroot : x ≠ r) :
    ∃! y, T.Adj x y ∧ T.dist r y + 1 = T.dist r x := by
  obtain ⟨p,hp⟩ := tree.connected.exists_walk_length_eq_dist x r
  have pn : ¬ p.Nil := Walk.not_nil_of_ne nonroot
  have xy := p.adj_snd pn
  have drop : T.dist r p.snd < T.dist r x := by
    have le := T.dist_le p.tail
    rw [T.dist_comm (u := p.snd) (v := r)] at le
    rw [T.dist_comm (u := x) (v := r)] at hp
    have len := p.length_tail_add_one pn
    omega
  have down : T.dist r p.snd + 1 = T.dist r x := by
    rcases tree.dist_eq_dist_add_one_of_adj r xy with lhs | rhs
    · exact lhs.symm
    · omega
  refine ⟨p.snd,⟨xy,down⟩,?_⟩
  rintro y ⟨edge,prev⟩
  obtain ⟨q,hq⟩ := tree.connected.exists_walk_length_eq_dist y r
  have len : (q.cons edge).length = T.dist x r := by
    rw [Walk.length_cons,hq,T.dist_comm (u := y) (v := r),T.dist_comm (u := x) (v := r)]
    exact prev
  obtain ⟨w,_,only⟩ := tree.existsUnique_path x r
  have same := (only (q.cons edge) ((q.cons edge).isPath_of_length_eq_dist len)).trans
    (only p (p.isPath_of_length_eq_dist hp)).symm
  simpa only [Walk.snd_cons] using congrArg (fun z : T.Walk x r => z.snd) same

structure Data (T : SimpleGraph A) (r : A) where
  parent : A → A
  odd : A → Bool
  rank : A → ℕ
  rootFixed : parent r = r
  rootEven : odd r = false
  alternates : ∀ x ≠ r, odd (parent x) = !odd x
  decreases : ∀ x ≠ r, rank (parent x) < rank x
  parentEdge : ∀ ⦃a b⦄, T.Adj a b → a = parent b ∨ b = parent a
  edges : ∀ x ≠ r, T.Adj (parent x) x

noncomputable def ofTree (T : SimpleGraph A) (tree : T.IsTree) (r : A) : Data T r := by
  classical
  let parent (x : A) : A := if hx : x=r then r else (uniquePrevious T tree r hx).exists.choose
  have close (x) (hx : x≠r) : T.Adj x (parent x) ∧ T.dist r (parent x)+1=T.dist r x := by
    simpa only [parent,dif_neg hx] using (uniquePrevious T tree r hx).exists.choose_spec
  have only (x) (hx : x≠r) {y : A} (edge : T.Adj x y) (up : T.dist r y+1=T.dist r x) :
      y=parent x := (uniquePrevious T tree r hx).unique ⟨edge,up⟩ (close x hx)
  let odd (x : A) : Bool := decide (T.dist r x % 2 = 1)
  refine ⟨parent,odd,T.dist r,by simp [parent],by simp [odd],?_,?_,?_,?_⟩
  · intro x hx
    have gap := (close x hx).2
    have different : (T.dist r (parent x) % 2 = 1) ↔ ¬ (T.dist r x % 2 = 1) := by omega
    simp only [odd,different,decide_not]
  · intro x hx
    have gap := (close x hx).2
    omega
  · intro a b edge
    rcases tree.dist_eq_dist_add_one_of_adj r edge with lr | rl
    · have ar : a≠r := by rintro rfl; simp at lr
      exact Or.inr (only a ar edge lr.symm)
    · have br : b≠r := by rintro rfl; simp at rl
      exact Or.inl (only b br edge.symm rl.symm)
  · intro x hx
    exact (close x hx).1.symm

end SteinerTreeRoot
