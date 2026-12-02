import notes.Erdos559.SteinerRegularTrimming
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Extending a partial embedding by one cycle

The attachment to previously placed vertices is distinct from the
within-cycle embedding. When a vertex has at most one earlier neighbor,
its attachment constraint is either vacuous or a neighborhood condition.
The local-to-global extension here works for any finite next block.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerCycleEmbedding

variable {F V : Type*}

def ValidOn (T : SimpleGraph F) (G : SimpleGraph V) (f : F → V) (S : Finset F) : Prop :=
  Set.InjOn f (S : Set F) ∧ ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → G.Adj (f x) (f y)

noncomputable def candidates (T : SimpleGraph F) (G : SimpleGraph V)
    (old : Finset F) (f : F → V) (v : F) (pool : Finset V) : Finset V :=
  pool.filter fun z => ∀ u ∈ old, T.Adj v u → G.Adj (f u) z

theorem mem_candidates {T : SimpleGraph F} {G : SimpleGraph V}
    {old : Finset F} {f : F → V} {v : F} {pool : Finset V} {z : V} :
    z ∈ candidates T G old f v pool ↔
      z ∈ pool ∧ ∀ u ∈ old, T.Adj v u → G.Adj (f u) z :=
  Finset.mem_filter

theorem candidates_unattached (T : SimpleGraph F) (G : SimpleGraph V)
    (old : Finset F) (f : F → V) (v : F) (pool : Finset V)
    (absent : ∀ u ∈ old, ¬ T.Adj v u) :
    candidates T G old f v pool = pool := by
  ext z
  exact mem_candidates.trans ⟨And.left, fun hz =>
    ⟨hz, fun u hu e => (absent u hu e).elim⟩⟩

theorem candidates_attached (T : SimpleGraph F) (G : SimpleGraph V)
    (old : Finset F) (f : F → V) (v a : F) (pool : Finset V)
    (ha : a ∈ old) (adj : T.Adj v a)
    (unique : ∀ u ∈ old, T.Adj v u → u = a) :
    candidates T G old f v pool = SteinerRegularTrimming.links G (f a) pool := by
  ext z
  refine mem_candidates.trans ⟨fun h => Finset.mem_filter.mpr ⟨h.1,h.2 a ha adj⟩, ?_⟩
  intro h
  obtain ⟨within, link⟩ := Finset.mem_filter.mp h
  exact ⟨within, fun u hu e => (unique u hu e).symm ▸ link⟩

/-- Each already placed target vertex is an anchor for at most three
vertices of a subcubic target. Injectivity is needed only on the parents. -/
theorem anchor_fiber [Fintype F] (T : SimpleGraph F) (target : ∀ v, T.degree v ≤ 3)
    (placed : F → V) (parent : F → F) (fallback : Finset F)
    (inj : Set.InjOn placed (fallback.image parent : Set F))
    (edge : ∀ v ∈ fallback, T.Adj (parent v) v) :
    ∀ x ∈ fallback.image (placed ∘ parent),
      (fallback.filter fun a => (placed ∘ parent) a = x).card ≤ 3 := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have within : (fallback.filter fun a => (placed ∘ parent) a = (placed ∘ parent) v) ⊆
      T.neighborFinset (parent v) := by
    intro w hw
    obtain ⟨hw, agree⟩ := Finset.mem_filter.mp hw
    have same := inj (Finset.mem_image_of_mem parent hw) (Finset.mem_image_of_mem parent hv) agree
    exact (T.mem_neighborFinset (parent v) w).mpr (same ▸ edge w hw)
  exact (Finset.card_le_card within).trans (target (parent v))

/-- A copy inside the next block extends the previous partial copy if
it picks unoccupied candidates and respects the attachments. -/
theorem extend (T : SimpleGraph F) (G : SimpleGraph V) (old next : Finset F)
    (apart : Disjoint old next) (f g : F → V)
    (before : ValidOn T G f old) (within : ValidOn T G g next)
    (pool : F → Finset V)
    (fits : ∀ v ∈ next, g v ∈ candidates T G old f v (pool v) \ old.image f) :
    ∃ h : F → V, ValidOn T G h (old ∪ next) ∧
      (∀ v ∈ old, h v = f v) ∧ (∀ v ∈ next, h v = g v) := by
  let h (x : F) := if x ∈ next then g x else f x
  have stepOld (v : F) (hv : v ∈ old) : h v = f v :=
    if_neg (fun hn => Finset.disjoint_left.mp apart hv hn)
  have stepNew (v : F) (hv : v ∈ next) : h v = g v := if_pos hv
  have separate {v w : F} (hv : v ∈ old) (hw : w ∈ next) : h v ≠ h w := by
    rw [stepOld v hv, stepNew w hw]
    exact fun eq => (Finset.mem_sdiff.mp (fits w hw)).2
      (Finset.mem_image.mpr ⟨v, hv, eq⟩)
  have connected {v w : F} (hv : v ∈ old) (hw : w ∈ next) (e : T.Adj v w) : G.Adj (h v) (h w) := by
    rw [stepOld v hv, stepNew w hw]
    exact (mem_candidates.mp (Finset.mem_sdiff.mp (fits w hw)).1).2 v hv e.symm
  refine ⟨h, ⟨?_, ?_⟩, stepOld, stepNew⟩
  · intro x hx y hy eq
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact before.1 hx hy (by simpa only [stepOld _ hx, stepOld _ hy] using eq)
    · exact (separate hx hy eq).elim
    · exact (separate hy hx eq.symm).elim
    · exact within.1 hx hy (by simpa only [stepNew _ hx, stepNew _ hy] using eq)
  · intro x hx y hy e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · simpa only [stepOld _ hx, stepOld _ hy] using before.2 x hx y hy e
    · exact connected hx hy e
    · exact (connected hy hx e.symm).symm
    · simpa only [stepNew _ hx, stepNew _ hy] using within.2 x hx y hy e

theorem contained_of_valid [Fintype F] (T : SimpleGraph F) (G : SimpleGraph V)
    (f : F → V) (valid : ValidOn T G f Finset.univ) : T.IsContained G := by
  let hom : T →g G := ⟨f, fun e => valid.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) e⟩
  exact ⟨hom.toCopy (fun _ _ same => valid.1 (Finset.mem_univ _) (Finset.mem_univ _) same)⟩

end SteinerCycleEmbedding
