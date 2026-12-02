import OMAReductions.R_oeis_a250204_R1

/-- At position n - 1, an exponent for the prime n * 6^k + 1.
Positions for n ≡ 4 mod 5 are unused. -/
private def exponents250204 : Array ℕ := #[
  1, 1, 1, 0, 1, 3, 1, 4, 0, 1, 1, 1, 1, 0, 2, 1,
  1, 1, 0, 5, 1, 4, 1, 0, 1, 1, 1, 2, 0, 1, 2, 1,
  1, 0, 1, 2, 1, 1, 0, 1, 5, 5, 2, 0, 1, 1, 1, 3,
  0, 2, 1, 1, 7, 0, 1, 1, 2, 1, 0, 2, 1, 1, 1, 0,
  2, 1, 8, 1, 0, 1, 2, 1, 1, 0, 7, 1, 1, 4, 0, 4,
  1, 2, 1, 0, 2, 5, 1, 2, 0, 1, 1, 2, 3, 0, 1, 1,
  9, 2, 0, 1, 1, 1, 1, 0, 1, 6, 1, 2, 0, 1, 3, 1,
  4, 0, 1, 2
]

private def exponent250204 (n : ℕ) : ℕ := exponents250204[n - 1]?.getD 0

-- The larger values use short Lucas certificates to avoid long trial divisions.
private theorem prime53_250204 : Nat.Prime 14836609 := by
  apply lucas_primality 14836609 (11 : ZMod 14836609)
  · change (11 : ZMod 14836609) ^ 14836608 = 1
    reduce_mod_char
  · intro q hq hqd
    have hm : q ∈ (14836608 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by decide⟩
    rw [show (14836608 : ℕ).primeFactors = {2, 3, 53} by decide +kernel] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · change (11 : ZMod 14836609) ^ 7418304 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 14836609) ^ 4945536 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 14836609) ^ 279936 ≠ 1
      reduce_mod_char
      decide

private theorem prime67_250204 : Nat.Prime 112534273 := by
  apply lucas_primality 112534273 (13 : ZMod 112534273)
  · change (13 : ZMod 112534273) ^ 112534272 = 1
    reduce_mod_char
  · intro q hq hqd
    have hm : q ∈ (112534272 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by decide⟩
    rw [show (112534272 : ℕ).primeFactors = {2, 3, 67} by decide +kernel] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · change (13 : ZMod 112534273) ^ 56267136 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 112534273) ^ 37511424 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 112534273) ^ 1679616 ≠ 1
      reduce_mod_char
      decide

private theorem prime75_250204 : Nat.Prime 20995201 := by
  apply lucas_primality 20995201 (13 : ZMod 20995201)
  · change (13 : ZMod 20995201) ^ 20995200 = 1
    reduce_mod_char
  · intro q hq hqd
    have hm : q ∈ (20995200 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by decide⟩
    rw [show (20995200 : ℕ).primeFactors = {2, 3, 5} by decide +kernel] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · change (13 : ZMod 20995201) ^ 10497600 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 20995201) ^ 6998400 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 20995201) ^ 4199040 ≠ 1
      reduce_mod_char
      decide

private theorem prime97_250204 : Nat.Prime 977536513 := by
  apply lucas_primality 977536513 (5 : ZMod 977536513)
  · change (5 : ZMod 977536513) ^ 977536512 = 1
    reduce_mod_char
  · intro q hq hqd
    have hm : q ∈ (977536512 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by decide⟩
    rw [show (977536512 : ℕ).primeFactors = {2, 3, 97} by decide +kernel] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · change (5 : ZMod 977536513) ^ 488768256 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 977536513) ^ 325845504 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 977536513) ^ 10077696 ≠ 1
      reduce_mod_char
      decide

private theorem prime106_250204 : Nat.Prime 4945537 := by
  apply lucas_primality 4945537 (10 : ZMod 4945537)
  · change (10 : ZMod 4945537) ^ 4945536 = 1
    reduce_mod_char
  · intro q hq hqd
    have hm : q ∈ (4945536 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by decide⟩
    rw [show (4945536 : ℕ).primeFactors = {2, 3, 53} by decide +kernel] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · change (10 : ZMod 4945537) ^ 2472768 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 4945537) ^ 1648512 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 4945537) ^ 93312 ≠ 1
      reduce_mod_char
      decide



private def certified250204 : List ℕ := [
  7, 13, 19, 31, 43, 61, 67, 73, 79, 97, 103, 109,
  127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241,
  271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397,
  409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571,
  577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 1009, 1117,
  1297, 1549, 1801, 2053, 2161, 2341, 2557, 2953, 3061, 3169, 3313, 3529,
  3889, 4177, 10369, 20089, 23977, 28513, 101089, 103681, 146449, 155521, 318817, 326593,
  668737, 4945537, 14836609, 20995201, 112534273, 977536513
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certified_sound250204 {p : ℕ} (h : p ∈ certified250204) : p.Prime := by
  simp only [certified250204, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime53_250204
    | exact prime67_250204
    | exact prime75_250204
    | exact prime97_250204
    | exact prime106_250204
    | norm_num

private def check250204 (n : ℕ) : Bool :=
  if n % 5 = 4 then true else
    decide (0 < exponent250204 n) && certified250204.contains (n * 6 ^ exponent250204 n + 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checked250204 : (List.range' 1 116).all check250204 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n hn _ hmod htop
  have hn' : n ∈ List.range' 1 116 := List.mem_range'_1.mpr ⟨hn, by omega⟩
  have h := List.all_eq_true.mp checked250204 n hn'
  simp only [check250204, if_neg hmod, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  exact ⟨exponent250204 n, h.1, certified_sound250204 h.2⟩
