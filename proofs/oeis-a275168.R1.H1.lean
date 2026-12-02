import OMAReductions.R_oeis_a275168_R1



private def shiftedUnion (bits : ℕ) (offsets : List ℕ) : ℕ :=
  offsets.foldr (fun offset acc => (bits <<< offset) ||| acc) 0

private theorem shiftedUnion_spec (bits : ℕ) (offsets : List ℕ) (n : ℕ) :
    (shiftedUnion bits offsets).testBit n = true ↔
      ∃ offset ∈ offsets, offset ≤ n ∧ bits.testBit (n - offset) = true := by
  induction offsets with
  | nil => simp [shiftedUnion]
  | cons offset offsets ih =>
    simp only [shiftedUnion, List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    change (offset ≤ n ∧ bits.testBit (n - offset) = true) ∨
      (shiftedUnion bits offsets).testBit n = true ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr hj, h⟩
    · rintro ⟨j, (rfl | hj), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩

private def squares : ℕ := shiftedUnion 1 ((List.range 428).map fun z => z ^ 2)
private def quadratic : ℕ := shiftedUnion squares ((List.range 247).map fun y => 3 * y ^ 2)
private def represented : ℕ := shiftedUnion quadratic ((List.range 57).map fun x => x ^ 3)

private theorem represented_spec (n : ℕ) (hn : n ≤ 182842) :
    represented.testBit n = true ↔ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2 := by
  simp only [represented, quadratic, squares, shiftedUnion_spec, List.mem_map, List.mem_range,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, hx, _, ⟨y, _, rfl⟩, hy, _, ⟨z, _, rfl⟩, hz, heq⟩
    exact ⟨x, y, z, by omega⟩
  · rintro ⟨x, y, z, h⟩
    have hx : x < 57 := by
      by_contra! hbig
      have hpow : 57 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hbig _
      norm_num at hpow
      omega
    have hy : y < 247 := by
      by_contra! hbig
      have hpow : 247 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hbig _
      norm_num at hpow
      omega
    have hz : z < 428 := by
      by_contra! hbig
      have hpow : 428 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hbig _
      norm_num at hpow
      omega
    refine ⟨x ^ 3, ⟨x, hx, rfl⟩, by omega, 3 * y ^ 2, ⟨y, hy, rfl⟩, by omega,
      z ^ 2, ⟨z, hz, rfl⟩, by omega, by omega⟩

private def exceptions : List ℕ := [
  6, 18, 23, 41, 42, 59, 78, 86, 96, 114,
  115, 123, 142, 187, 195, 205, 213, 214, 240, 261,
  262, 266, 303, 322, 329, 330, 383, 423, 478, 501,
  510, 581, 610, 618, 642, 682, 690, 698, 761, 774,
  807, 865, 870, 906, 959, 963, 990, 1206, 1222, 1230,
  1234, 1302, 1312, 1314, 1320, 1346, 1411, 1697, 1706, 1781,
  1896, 2067, 2086, 2111, 2130, 2194, 2310, 2427, 2446, 2571,
  2607, 2656, 2688, 2706, 2762, 2886, 2903, 3066, 3274, 3390,
  3750, 3930, 3966, 4174, 4272, 4290, 4446, 4570, 4758, 4778,
  4866, 5155, 5315, 5478, 5713, 5920, 6270, 6334, 6602, 6622,
  6944, 7146, 7179, 7187, 7242, 7773, 7854, 7926, 8070, 8530,
  8658, 9041, 9635, 10278, 10710, 11022, 11115, 11418, 12633, 13410,
  13982, 14082, 14290, 15874, 16126, 16315, 16434, 18730, 19670, 19998,
  20606, 23562, 25730, 30094, 30282, 32118, 37886, 44510, 47842, 49029,
  51198, 51810, 55590, 60270, 61206, 70286, 78486, 100266, 137490, 182842
]

/- Bitwise union gives the exact sumset within the cutoff. The kernel checks the
complement against the listed exceptions. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem checkedComplement :
    (represented % 2 ^ 182843) ^^^ (2 ^ 182843 - 1) = shiftedUnion 1 exceptions := by
  decide +kernel

private theorem exceptions_spec (n : ℕ) (hn : n ≤ 182842) :
    n ∈ exceptions ↔ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2 := by
  have heq := congrArg (fun mask : ℕ => mask.testBit n) checkedComplement
  have hlt : n < 182843 := by omega
  have hmask : (shiftedUnion 1 exceptions).testBit n = true ↔ n ∈ exceptions := by
    rw [shiftedUnion_spec]
    simp only [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨k, hk, hkn, he⟩
      have : k = n := by omega
      exact this ▸ hk
    · intro h
      exact ⟨n, h, le_rfl, Nat.sub_self n⟩
  rw [← hmask, ← represented_spec n hn]
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.true_and] at heq
  rw [← heq]
  cases represented.testBit n <;> decide

private theorem exception_bounds :
    (exceptions.all (fun n => decide (0 < n ∧ n ≤ 182842))) = true := by decide +kernel

private theorem exception_card : exceptions.toFinset.card = 150 := by decide +kernel

private theorem last_exception : 182842 ∈ exceptions := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a275168_R1.H1 := by
  have hset :
      {n : ℕ | 0 < n ∧ n ≤ 182842 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2}
        = (exceptions.toFinset : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨_, hn, h⟩
      exact (exceptions_spec n hn).2 h
    · intro h
      have hn := of_decide_eq_true (List.all_eq_true.mp exception_bounds n h)
      exact ⟨hn.1, hn.2, (exceptions_spec n hn.2).1 h⟩
  exact ⟨by rw [hset, Set.ncard_coe_finset, exception_card],
    (exceptions_spec 182842 le_rfl).1 last_exception⟩
