import notes.Erdos559.SteinerInheritancePruning
import notes.Erdos559.SteinerInheritanceTrim

/-!
# Prepared reserve and inherited cycle cells

From the cover bound on all original pairs, prepare one reserve and
two disjoint sets of ten cycle cells for the conditional embedding.
-/

open Finset SimpleGraph
open SteinerInheritanceSampling SteinerInheritanceConditioning SteinerInheritancePruning
open scoped Classical

namespace SteinerPreparedInheritedCells

abbrev Label := Bool × Fin 10
abbrev Cell := Option Label

/-- The trimmed cycle cells and reserve satisfy the local input fields
of the inherited-cell embedding. -/
structure Prepared {V : Type*} (R : SimpleGraph V) (original : Cell → Finset V)
    (p ε₀ d₀ ε d : ℝ) (want full : ℕ) where
  active : Finset V
  reserve : Finset V
  cells : Label → Finset V
  reserveSub : reserve ⊆ original none
  cellSubs : ∀ i, cells i ⊆ original (some i)
  reserveSize : (3/8:ℝ)*(original none).card ≤ reserve.card
  cellSizes : ∀ i, (3/8:ℝ)*(original (some i)).card ≤ (cells i).card
  apart : Pairwise fun i j => Disjoint (cells i) (cells j)
  startLinks : ∀ a ∈ reserve, ∀ i,
    full ≤ (SteinerRegularTrimming.links (onActive R active) a (cells i)).card
  cycleLinks : ∀ i, ∀ x ∈ cells i, ∀ j, i.2 ≠ j.2 →
    full ≤ (SteinerRegularTrimming.links (onActive R active) x (cells j)).card
  reserveReg : ∀ i, SparsePairs.Regular (onActive R active) ε₀ p reserve (cells i)
  reserveDense : ∀ i, d₀ ≤ SparsePairs.density (onActive R active) reserve (cells i)
  inherit : ∀ a b : Label, a ≠ b → ∀ X Y : Finset V,
    X ⊆ cells a → Y ⊆ cells b → X.card = want → Y.card = want →
    ∀ x y : V, x ∉ cells a → x ∉ cells b → y ∉ cells a → y ∉ cells b →
    (∀ u ∈ X, (onActive R active).Adj u x) → (∀ v ∈ Y, (onActive R active).Adj v y) →
      SparsePairs.Regular (onActive R active) ε p X Y ∧
        d ≤ SparsePairs.density (onActive R active) X Y

/-- Deleting all small covers and trimming the 21 cells together gives
the regular reserve, degree margins, and inherited cycle candidates. -/
theorem prepare {V : Type*} [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V)))
    (original : Cell → Finset V) (bad : Cell → Cell → Finset (Finset V × Finset V))
    (mCover want full : ℕ) (wantPos : 0 < want) {p ε₀ d₀ ε d : ℝ}
    (p0 : 0 ≤ p) (εpos : 0 < ε₀) (εquarter : ε₀ < 1/4)
    (dense0 : 0 ≤ d₀-ε₀*p) (linkRoom : 2*ε₀*p ≤ (d₀-ε₀*p)/4)
    (trimBudget : 20*(2*ε₀) ≤ 1/4)
    (coverBudget : ∀ i, (((Fintype.card Cell)^2*(2*mCover) : ℕ) : ℝ) ≤
      (1/2:ℝ)*(original i).card)
    (fullFit : ∀ i : Label, (full:ℝ) ≤ (d₀-ε₀*p)/4*(original (some i)).card)
    (regular : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular R ε₀ p (original i) (original j))
    (dense : ∀ ⦃i j⦄, i ≠ j → d₀ ≤ SparsePairs.density R (original i) (original j))
    (detect : ∀ i j, i ≠ j → ∀ X ⊆ original i, ∀ Y ⊆ original j,
      X.card = want → Y.card = want →
      ¬ (SparsePairs.Regular R ε p X Y ∧ d ≤ SparsePairs.density R X Y) →
      (X,Y) ∈ bad i j)
    (small : ∀ i j, i ≠ j →
      ¬ largeCover (original i) (original j) (bad i j) mCover
        (D \ cut (original i) (original j))) :
    Nonempty (Prepared R original p (4*ε₀) (d₀-3*ε₀*p) ε d want full) := by
  have originalApart : Pairwise fun i j => Disjoint (original i) (original j) :=
    fun _ _ e => (regular e).1
  obtain ⟨C,cap,activeExists⟩ :=
    inherit_after_covers R D host original originalApart bad mCover want wantPos ε p d detect small
  have capReal : (C.card:ℝ) ≤ (((Fintype.card Cell)^2*(2*mCover) : ℕ) : ℝ) := by
    exact_mod_cast cap
  have smallCover (i : Cell) : (C.card:ℝ) ≤ (1/2:ℝ)*(original i).card :=
    capReal.trans (coverBudget i)
  have size : Fintype.card Cell ≤ 20+1 := by
    simp [Cell,Label,Fintype.card_option,Fintype.card_prod]
  obtain ⟨trimmed,kept,link,quality⟩ :=
    SteinerInheritanceTrim.trim_complete_after_cover R original C 20 size
      p0 εpos εquarter dense0 linkRoom (by simpa using trimBudget) smallCover
      (fun {_ _} e => regular e) (fun {_ _} e => dense e)
  obtain ⟨active,_,trim,_ , inherited⟩ :=
    activeExists trimmed (fun i => (kept i).1) (fun i => (kept i).2.1)
  have activeMembers (i : Cell) : trimmed i ⊆ active := by
    intro x hx
    exact (Finset.mem_inter.mp (trim i ▸ hx)).2
  have linkActive {i j : Cell} (ij : i ≠ j) (x : V) (hx : x ∈ trimmed i)
      (jLabel : Label) (hj : j = some jLabel) :
      full ≤ (SteinerRegularTrimming.links (onActive R active) x (trimmed j)).card := by
    rw [links_onActive R active (trimmed j) (activeMembers i hx) (activeMembers j)]
    subst j
    exact_mod_cast (fullFit jLabel).trans (link ij x hx)
  have reserveQuality (i : Label) :
      SparsePairs.Regular (onActive R active) (4*ε₀) p (trimmed none) (trimmed (some i)) ∧
        d₀-3*ε₀*p ≤ SparsePairs.density (onActive R active) (trimmed none) (trimmed (some i)) :=
    (quality_onActive R active (trimmed none) (trimmed (some i)) (4*ε₀) p (d₀-3*ε₀*p)
      (activeMembers none) (activeMembers (some i))).mpr (quality (by simp))
  refine ⟨{
    active := active
    reserve := trimmed none
    cells := fun i => trimmed (some i)
    reserveSub := (kept none).1
    cellSubs := fun i => (kept (some i)).1
    reserveSize := (kept none).2.2
    cellSizes := fun i => (kept (some i)).2.2
    apart := ?_
    startLinks := ?_
    cycleLinks := ?_
    reserveReg := fun i => (reserveQuality i).1
    reserveDense := fun i => (reserveQuality i).2
    inherit := ?_ }⟩
  · intro i j ij
    have ne : (some i : Cell) ≠ some j := fun e => ij (Option.some.inj e)
    exact (originalApart ne).mono (kept (some i)).1 (kept (some j)).1
  · intro x hx j
    exact linkActive (by simp) x hx j rfl
  · intro i x hx j labels
    have ne : (some i : Cell) ≠ some j :=
      fun e => labels (congrArg Prod.snd (Option.some.inj e))
    exact linkActive ne x hx j rfl
  · intro i j ij X Y xSub ySub xCard yCard x y xI xJ yI yJ left right
    have ne : (some i : Cell) ≠ some j := fun e => ij (Option.some.inj e)
    exact inherited (some i) (some j) ne X xSub Y ySub xCard yCard
      x y xI xJ yI yJ left right

end SteinerPreparedInheritedCells

