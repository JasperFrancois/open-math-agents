import Mathlib.Data.Finset.Basic
import Mathlib.Order.Filter.Basic

/-!
# Selecting a sequence from eventual robust witnesses

The chosen block family is projected from the same stored witness that
supplies the matching and deletion data.
-/

open Filter

namespace SteinerRobustWitnessSequence

/-- Choose one witness whenever the witness type is nonempty and project its
selected block family. The projection and stored witness agree eventually. -/
theorem choose {S : Type*} {l : Filter S} (n : S → ℕ) {W : S → Type*}
    (selectedOf : ∀ a, W a → Finset (Finset (Fin (n a))))
    (available : ∀ᶠ a in l, Nonempty (W a)) :
    ∃ (selected : ∀ a, Finset (Finset (Fin (n a)))) (witness : ∀ a, Option (W a)),
      (∀ a, ¬ Nonempty (W a) → witness a = none ∧ selected a = ∅) ∧
      ∀ᶠ a in l, ∃ w : W a, witness a = some w ∧ selected a = selectedOf a w := by
  classical
  let witness (a : S) : Option (W a) :=
    if h : Nonempty (W a) then some (Classical.choice h) else none
  let selected (a : S) : Finset (Finset (Fin (n a))) :=
    (witness a).elim ∅ (selectedOf a)
  refine ⟨selected,witness,?_,?_⟩
  · intro a ha
    have absent : witness a = none := by simp only [witness,dif_neg ha]
    exact ⟨absent,by simp only [selected,absent,Option.elim_none]⟩
  · apply available.mono
    intro a ha
    have present : witness a = some (Classical.choice ha) := by
      simp only [witness,dif_pos ha]
    exact ⟨Classical.choice ha,present,by simp only [selected,present,Option.elim_some]⟩

end SteinerRobustWitnessSequence
