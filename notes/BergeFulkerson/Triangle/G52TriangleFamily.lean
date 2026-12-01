import TriangleCovers
import NoThreeColor
import CoverBridgeless
import G52MatchingIndex

/-!
# An iterated family of cubic matching-cover examples

Starting with the 52-vertex graph of Goedgebeur et al., one can take
successive vertex-to-triangle expansions. The family has a member of every
even order at least 52. Each member has perfect matching index four and an
exact six-matching double cover, and satisfies the cubic, bridgeless,
non-three-edge-colourable hypotheses of the Berge reduction.
-/

open SimpleGraph TriangleCovers OMA.PetersenDisproof
open scoped Classical

namespace BergeTriangleExamples

theorem every_even_order (t : ℕ) :
    ∃ (W : Type) (fin : Fintype W) (H : SimpleGraph W) (dec : DecidableRel H.Adj),
      letI := fin
      letI := dec
      From G52 t H ∧ Fintype.card W = 52+2*t ∧
        BergeFulkersonConjecture.IsCubic H ∧ H.IsBridgeless ∧ ¬H.lineGraph.Colorable 3 ∧
        IsLeast {k : ℕ | HasCover H k} 4 ∧
        ∃ M, BergeFulkersonConjecture.IsPerfectMatchingCover H 6 2 M := by
  obtain ⟨W,fin,H,dec,_,expansions,card,reg,yes,no,M,cover⟩ :=
    iterate G52 (0 : V) OMA.PetersenDisproof.cubic ⟨G52Covers.four,G52Covers.four_cover⟩
      BergeThreeCover.g52_no_three_matchings ⟨G52Covers.six,G52Covers.six_double_cover⟩ t
  let _ := fin
  let _ := dec
  refine ⟨W,fin,H,dec,expansions,?_,reg,CoverBridgeless.six_two H M cover,
    BergeNoThreeColor.not_colorable_of_no_three_cover H no,least_four H yes no,M,cover⟩
  simpa only [Fintype.card_fin] using card

end BergeTriangleExamples
