import TriangleDegree
import TriangleDescent
import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-!
# Matching covers under cubic triangle expansion

Any perfect-matching cover lifts without changing the multiplicity at the
base edge associated to each expanded edge. A three-matching cover descends.
Thus a cubic graph with perfect matching index four and no three-matching
cover retains that index under expansion.
-/

open SimpleGraph TriangleLift
open scoped Classical

namespace TriangleCovers

def HasCover {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : Fin k → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

def NoThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsMatching) ∧
    ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

theorem lift_cover {V : Type*} (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i, port i=x)
    {k : ℕ} (covered : HasCover G k) : HasCover (expand G v port) k := by
  obtain ⟨M,perfect,cover⟩ := covered
  refine ⟨fun i => lift G v port (M i),fun i => lift_perfect G v port ports _ (perfect i),?_⟩
  intro e he
  obtain ⟨t,ht,eq⟩ := project_edge G v port ports e he
  obtain ⟨i,hi⟩ := cover t ht
  exact ⟨i,(eq (M i)).mpr hi⟩

theorem lift_exact {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i, port i=x)
    {k r : ℕ} (M : Fin k → G.Subgraph) (cov : BergeFulkersonConjecture.IsPerfectMatchingCover G k r M) :
    BergeFulkersonConjecture.IsPerfectMatchingCover (expand G v port) k r (fun i => lift G v port (M i)) := by
  refine ⟨fun i => lift_perfect G v port ports _ (cov.1 i),?_⟩
  intro e he
  obtain ⟨t,ht,eq⟩ := project_edge G v port ports e he
  refine Eq.trans ?_ (cov.2 t ht)
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact eq (M i)

theorem no_three {V : Type*} (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i, port i=x)
    (base : NoThree G) : NoThree (expand G v port) := by
  rintro ⟨M,hm,cover⟩
  exact base (TriangleDescent.three_cover_descends port ports M hm cover)

theorem least_four {V : Type*} (G : SimpleGraph V) (yes : HasCover G 4) (no : NoThree G) :
    IsLeast {k : ℕ | HasCover G k} 4 := by
  refine ⟨yes,?_⟩
  rintro k ⟨M,pm,cover⟩
  by_contra! less
  let N (j : Fin 3) : G.Subgraph := if h : j.val < k then M ⟨j.val,h⟩ else ⊥
  apply no
  refine ⟨N,?_,?_⟩
  · intro j
    by_cases h : j.val < k
    · simpa only [N,dif_pos h] using (pm ⟨j.val,h⟩).1
    · simp only [N,dif_neg h]
      intro x hx
      exact False.elim hx
  · intro e he
    obtain ⟨i,hi⟩ := cover e he
    exact ⟨⟨i.val,by omega⟩,by simpa only [N,dif_pos i.isLt] using hi⟩

/-- An explicit succession of the triangle expansions above. -/
inductive From {V : Type} (G : SimpleGraph V) : (t : ℕ) → {W : Type} → SimpleGraph W → Prop where
  | start : From G 0 G
  | step {t : ℕ} {W : Type} {H : SimpleGraph W} (prior : From G t H) (v : W)
      (port : Fin 3 ↪ Outside v) (ports : ∀ x : Outside v, H.Adj v x.val ↔ ∃ i, port i=x) :
      From G (t+1) (expand H v port)

theorem iterate {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (cubic : ∀ x, G.degree x=3) (yes : HasCover G 4) (no : NoThree G)
    (dbl : ∃ M, BergeFulkersonConjecture.IsPerfectMatchingCover G 6 2 M) (t : ℕ) :
    ∃ (W : Type) (fin : Fintype W) (H : SimpleGraph W) (dec : DecidableRel H.Adj),
      letI := fin
      letI := dec
      Nonempty W ∧ From G t H ∧ Fintype.card W = Fintype.card V+2*t ∧
        (∀ x, H.degree x=3) ∧ HasCover H 4 ∧ NoThree H ∧
        ∃ M, BergeFulkersonConjecture.IsPerfectMatchingCover H 6 2 M := by
  induction t with
  | zero =>
    exact ⟨V,inferInstance,G,inferInstance,⟨v⟩,.start,by omega,cubic,yes,no,dbl⟩
  | succ t ih =>
    obtain ⟨W,fin,H,dec,⟨x⟩,built,order,reg,cover,obstruct,M,double⟩ := ih
    let _ := fin
    let _ := dec
    obtain ⟨port,good⟩ := TriangleDegree.ports_of_degree H x (reg x)
    refine ⟨Vertex x,inferInstance,expand H x port,inferInstance,⟨Sum.inr 0⟩,
      .step built x port good,?_,TriangleDegree.cubic H x port good reg,
      lift_cover H x port good cover,no_three H x port good obstruct,
      (fun i => lift H x port (M i)),lift_exact H x port good M double⟩
    rw [TriangleDegree.order,order]
    omega

end TriangleCovers
