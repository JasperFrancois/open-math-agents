import TriangleCovers
import NoThreeColor
import BridgeDescent
import TriangleContraction

/-!
# Smaller graphs and a search for a counterexample to Berge's conjecture

Transport perfect-matching covers along graph isomorphisms, and recover the
five-cover in the three-edge-colourable case. These two steps allow the
minimality assumption below to range only over the open snark case.
-/

open SimpleGraph TriangleCovers
open scoped Classical

namespace TriangleMinimal
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem transport (E : G ≃g H) {k : ℕ} (p : HasCover G k) : HasCover H k := by
  obtain ⟨M,pm,all⟩ := p
  refine ⟨fun i => (M i).map E.toHom,?_,?_⟩
  · intro i
    refine ⟨Subgraph.IsMatching.map E.toHom E.injective (pm i).1,?_⟩
    intro w
    exact ⟨E.symm w,(pm i).2 _,E.apply_symm_apply _⟩
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have edge : G.Adj (E.symm x) (E.symm y) := E.symm.map_adj_iff.mpr he
      obtain ⟨i,hi⟩ := all s(E.symm x,E.symm y) edge
      refine ⟨i,?_⟩
      rw [Subgraph.edgeSet_map]
      refine ⟨s(E.symm x,E.symm y),hi,?_⟩
      change s(E (E.symm x),E (E.symm y)) = s(x,y)
      simp

theorem five_of_three (cover : HasCover G 3) : HasCover G 5 := by
  obtain ⟨M,pm,all⟩ := cover
  let f (j : Fin 5) : Fin 3 := if h : j.val<3 then ⟨j.val,h⟩ else 0
  refine ⟨fun j => M (f j),fun j => pm _,?_⟩
  intro e he
  obtain ⟨i,hi⟩ := all e he
  exact ⟨⟨i.val,by omega⟩,by simpa only [f,dif_pos i.isLt] using hi⟩

/-- All smaller instances of the non-three-edge-colourable branch have a five-cover. -/
def SmallerSnarksCovered (n : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] [DecidableEq T] (K : SimpleGraph T) [DecidableRel K.Adj],
    Fintype.card T < n → (∀ x, K.degree x=3) → K.IsBridgeless →
    ¬ K.lineGraph.Colorable 3 → HasCover K 5

theorem smaller_covered {T : Type} [Fintype T] [DecidableEq T] (K : SimpleGraph T) [DecidableRel K.Adj]
    {n : ℕ} (previous : SmallerSnarksCovered n) (lt : Fintype.card T<n)
    (cubic : ∀ x, K.degree x=3) (bridges : K.IsBridgeless) : HasCover K 5 := by
  by_cases col : K.lineGraph.Colorable 3
  · exact five_of_three (BergeNoThreeColor.perfect_cover_of_cubic_colorable K cubic col)
  · exact previous T K lt cubic bridges col

theorem expansion_covered {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (port : Fin 3 ↪ TriangleLift.Outside v)
    (ports : ∀ x : TriangleLift.Outside v, G.Adj v x.val ↔ ∃ i, port i=x)
    (cubic : ∀ x, G.degree x=3) (bridges : (TriangleLift.expand G v port).IsBridgeless)
    (previous : SmallerSnarksCovered (Fintype.card (TriangleLift.Vertex v))) :
    HasCover (TriangleLift.expand G v port) 5 := by
  apply TriangleCovers.lift_cover G v port ports
  apply smaller_covered G previous _ cubic (BridgeDescent.bridgeless_descends G v port ports bridges)
  have h := TriangleDegree.order v
  simp only [← Nat.card_eq_fintype_card] at h ⊢
  omega

/-- A triangle with three distinct outside neighbours cannot occur in a
smallest counterexample: its contraction has two fewer vertices. -/
theorem covered_of_attached_triangle {T : Type} [Fintype T] (K : SimpleGraph T)
    [DecidableRel K.Adj] (cubic : ∀ x, K.degree x=3) (bridges : K.IsBridgeless)
    (previous : SmallerSnarksCovered (Fintype.card T)) (t : Fin 3 ↪ T)
    (port : Fin 3 ↪ TriangleContraction.OutsideTriangle t)
    (triangle : ∀ i j, i ≠ j → K.Adj (t i) (t j))
    (attachment : ∀ i (x : TriangleContraction.OutsideTriangle t),
      K.Adj (t i) x.val ↔ port i = x) : HasCover K 5 := by
  let C := TriangleContraction.contract K t port
  let arms := TriangleContraction.ports t port
  have ok := TriangleContraction.ports_ok K t port
  let iso := TriangleContraction.expandIso K t port triangle attachment
  have up : (TriangleLift.expand C none arms).IsBridgeless := BridgeDescent.bridgeless_of_iso iso bridges
  have down := BridgeDescent.bridgeless_descends C none arms ok up
  have lt : Fintype.card (Option (TriangleContraction.OutsideTriangle t)) < Fintype.card T := by
    have size := TriangleContraction.order t
    simp only [← Nat.card_eq_fintype_card] at size ⊢
    omega
  have base := smaller_covered C previous lt (TriangleContraction.cubic K t port triangle attachment cubic) down
  exact transport iso (TriangleCovers.lift_cover C none arms ok base)

end TriangleMinimal
