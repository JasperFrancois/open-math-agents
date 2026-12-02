import OMAStatements.S_oeis_a096369
import Mathlib

/-!
The two outer positions are controlled by Bertrand's postulate.
The remaining issue is positivity at strict interior bit positions.
-/

namespace OMA.R_oeis_a096369_R1

open OMA.S_oeis_a096369

def H1 : Prop := ∀ n : ℕ, 1 < n → 0 < T n 0 ∧ 0 < T n (n - 1)

def H2 : Prop := ∀ n k : ℕ, 1 < n → 0 < k → k < n - 1 → 0 < T n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096369.main := by
  intro outer inner n k hn hk
  by_cases first : k = 0
  · subst k
    exact (outer n hn).1
  by_cases last : k = n - 1
  · subst k
    exact (outer n hn).2
  exact inner n k hn (by omega) (by omega)

end OMA.R_oeis_a096369_R1
