import notes.Erdos559.SteinerCoreCell
import notes.Erdos559.SteinerMatchingLayerMono

/-!
# Using the monochromatic tree theorem in the reserved cell

A clique blow-up of size at least two has no isolated vertices. A copy
in a graph whose edges all lie inside a cell therefore has its entire
image in the cell. This connects the matching-layer universality
theorem to the initial step of the cycle embedding.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerLayeringTree

variable {V A : Type*}

theorem blowup_neighbor (T : SimpleGraph A) {k : ℕ} (two : 2 ≤ k)
    (x : A × Fin k) : ∃ y, (SteinerCubeTransfer.cliqueBlowup T (Fin k)).Adj x y := by
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  by_cases atZero : x.2 = z
  · have ne : x.2 ≠ o := by
      intro eq
      have impossible : (0 : ℕ) = 1 := congrArg Fin.val (atZero.symm.trans eq)
      omega
    exact ⟨(x.1,o),Or.inl ⟨rfl,ne⟩⟩
  · exact ⟨(x.1,z),Or.inl ⟨rfl,atZero⟩⟩

theorem universal_in_cell (H R : SimpleGraph V) (S : Finset V) {n D k : ℕ}
    (two : 2 ≤ k)
    (universal : SteinerMonochromaticTree.Universal
      (SteinerMatchingLayerMono.restrictTo H S ⊓ R) n D k)
    (B : Type) [Fintype B] (T : SimpleGraph B) (tree : T.IsTree)
    (order : Fintype.card B ≤ n) (degree : ∀ b, T.degree b ≤ D) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained (R.induce (S : Set V)) := by
  obtain ⟨f⟩ := universal B T tree order degree
  have inside (x : B × Fin k) : f x ∈ S := by
    obtain ⟨y,e⟩ := blowup_neighbor T two x
    exact (f.toHom.map_adj e).1.1
  let lift : (SteinerCubeTransfer.cliqueBlowup T (Fin k)) →g (R.induce (S : Set V)) :=
    ⟨fun x => ⟨f x,inside x⟩,fun e => (f.toHom.map_adj e).2⟩
  exact ⟨lift.toCopy (fun _ _ h => f.injective (congrArg Subtype.val h))⟩

theorem start_from_universal {F : Type} [Fintype F] [Nonempty V]
    (G : SimpleGraph F) (H R : SimpleGraph V)
    (core : Finset F) (anchor : Finset V) {I : Type*} (cells : I → Finset V)
    (D minimum full n : ℕ) (hD : 0 < D) (hm : 3 ≤ minimum) (degree : ∀ x, G.degree x ≤ D)
    (short : ∀ S ⊆ core, ¬ SteinerCycleDecomposition.LongCycle G minimum S)
    (order : max 1 core.card ≤ n)
    (apart : ∀ i, Disjoint anchor (cells i))
    (links : ∀ x ∈ anchor, ∀ i, full ≤ (SteinerRegularTrimming.links R x (cells i)).card)
    (universal : let L := minimum-1
      let C := (L/2+2)*D^(L/2+1)
      SteinerMonochromaticTree.Universal (SteinerMatchingLayerMono.restrictTo H anchor ⊓ R) n (D*C+2) C) :
    ∃ f : F → V, SteinerCycleEmbedding.ValidOn G R f core ∧
      (∀ x ∈ core, ∀ i, f x ∉ cells i) ∧
      ∀ x ∈ core, ∀ i, full ≤ (SteinerRegularTrimming.links R (f x) (cells i)).card := by
  let L := minimum-1
  let C := (L/2+2)*D^(L/2+1)
  have two : 2 ≤ C := by
    calc
      2 ≤ L/2+2 := by omega
      _ = (L/2+2)*1 := (Nat.mul_one _).symm
      _ ≤ C := Nat.mul_le_mul_left _ (Nat.pow_pos hD)
  apply core_in_cell G R core anchor cells D minimum full hD hm degree short apart links
  dsimp only
  intro B _ T tree size deg
  exact universal_in_cell H R anchor two universal B T tree (size.trans order) deg

end SteinerLayeringTree
