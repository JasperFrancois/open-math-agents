import OMAReductions.R_oeis_a096369_R1

open OMA.S_oeis_a096369

theorem OMA.solution : OMA.R_oeis_a096369_R1.H1 := by
  intro n hn
  let B : ℕ := 2 ^ (n - 1)
  have Btwo : 2 ≤ B := by
    change 2 ≤ 2 ^ (n - 1)
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show (1 : ℕ) ≤ n - 1 by omega)
  have Bpos : 0 < B := by omega
  obtain ⟨p, hp, above, upper⟩ := Nat.exists_prime_lt_and_le_two_mul B Bpos.ne'
  obtain ⟨q, odd⟩ := hp.odd_of_ne_two (by omega)
  have parity : p % 2 = 1 := by omega
  have strict : p < 2 * B := by omega
  have power : 2 ^ n = 2 * B := by
    have e : n = n - 1 + 1 := by omega
    calc
      2 ^ n = 2 ^ (n - 1 + 1) := congrArg (fun j : ℕ => 2 ^ j) e
      _ = 2 * B := by rw [pow_succ]; exact Nat.mul_comm ..
  have interval : p ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n) :=
    Finset.mem_Ico.mpr ⟨above.le, power.symm ▸ strict⟩
  have lowerDiv : 1 ≤ p / B := (Nat.le_div_iff_mul_le Bpos).mpr (by simpa only [one_mul] using above.le)
  have upperDiv : p / B < 2 := (Nat.div_lt_iff_lt_mul Bpos).mpr strict
  have leading : p / B = 1 := by omega
  constructor
  · apply Finset.card_pos.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨interval, hp, ?_⟩⟩
    simpa only [pow_zero, Nat.div_one] using parity
  · apply Finset.card_pos.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨interval, hp, ?_⟩⟩
    change (p / B) % 2 = 1
    rw [leading]
