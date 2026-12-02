import OMAReductions.R_oeis_a038589_R2
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The norm on the Eisenstein integers is the quadratic form of the hexagonal lattice.
Coprime norm counts multiply on associate classes. The three types of rational prime
then give the local factors of the divisor sum for the character modulo three.
Summing the norm counts, including the origin, gives the floor formula.
-/
namespace OMA.EisensteinDivisor

open Finset

abbrev EisensteinInt := QuadraticAlgebra ℤ (-1) 1

theorem eisensteinNorm (z : EisensteinInt) :
    z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem squareNormBounds (z : EisensteinInt) :
    z.re ^ 2 ≤ 2 * z.norm ∧ z.im ^ 2 ≤ 2 * z.norm := by
  rw [eisensteinNorm]
  constructor
  · nlinarith [sq_nonneg (z.re + z.im), sq_nonneg z.im]
  · nlinarith [sq_nonneg (z.re + z.im), sq_nonneg z.re]

theorem eisensteinNorm_eq_zero_iff (z : EisensteinInt) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro hn
    obtain ⟨hre, him⟩ := squareNormBounds z
    rw [hn, mul_zero] at hre him
    have hr : z.re = 0 := by simpa [sq_nonpos_iff] using hre
    have hi : z.im = 0 := by simpa [sq_nonpos_iff] using him
    ext <;> simp [hr, hi]
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

theorem quadraticNoRoot (r : ℚ) : r ^ 2 ≠ (-1 : ℚ) + 1 * r := by
  intro h
  nlinarith [sq_nonneg (2 * r - 1)]

theorem roundedNormBound (x y : ℚ) :
    (x - (round x : ℤ)) ^ 2 + (x - (round x : ℤ)) * (y - (round y : ℤ)) +
      (y - (round y : ℤ)) ^ 2 ≤ 3 / 4 := by
  have sq_round (t : ℚ) : (t - (round t : ℤ)) ^ 2 ≤ 1 / 4 := by
    calc
      _ = |t - (round t : ℤ)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / 2 : ℚ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2
      _ = 1 / 4 := by norm_num
  nlinarith [sq_round x, sq_round y,
    sq_nonneg ((x - (round x : ℤ)) - (y - (round y : ℤ)))]

abbrev EisensteinRat := QuadraticAlgebra ℚ (-1) 1

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 1 * r) := ⟨quadraticNoRoot⟩

def toEisensteinRat : EisensteinInt →+* EisensteinRat where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change ((1 : ℤ) : ℚ) = 1
      norm_num
    · change ((0 : ℤ) : ℚ) = 0
      norm_num
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

theorem toEisensteinRat_injective : Function.Injective toEisensteinRat := by
  intro z w h
  apply QuadraticAlgebra.ext
  · have hre : (z.re : ℚ) = w.re := congrArg QuadraticAlgebra.re h
    exact_mod_cast hre
  · have him : (z.im : ℚ) = w.im := congrArg QuadraticAlgebra.im h
    exact_mod_cast him

theorem norm_toEisensteinRat (z : EisensteinInt) :
    (toEisensteinRat z).norm = (z.norm : ℚ) := by
  simp [QuadraticAlgebra.norm_def, toEisensteinRat]

theorem eisensteinNorm_nonneg (z : EisensteinInt) : 0 ≤ z.norm := by
  have h := (squareNormBounds z).1
  nlinarith [sq_nonneg z.re]

theorem eisensteinNorm_pos {z : EisensteinInt} (hz : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (eisensteinNorm_nonneg z) (Ne.symm (mt (eisensteinNorm_eq_zero_iff z).mp hz))

def eisensteinQuotient (z w : EisensteinInt) : EisensteinInt :=
  let q := toEisensteinRat z / toEisensteinRat w
  ⟨round q.re, round q.im⟩

theorem eisensteinQuotient_zero (z : EisensteinInt) : eisensteinQuotient z 0 = 0 := by
  ext <;> simp [eisensteinQuotient]

theorem eisensteinRemainder_small (z w : EisensteinInt) (hw : w ≠ 0) :
    (z - w * eisensteinQuotient z w).norm < w.norm := by
  let a := toEisensteinRat z
  let b := toEisensteinRat w
  let q := toEisensteinRat (eisensteinQuotient z w)
  have hb : b ≠ 0 := fun h => hw (toEisensteinRat_injective (h.trans (map_zero _).symm))
  have hq : (a / b - q).norm < 1 := by
    have hre : (a / b - q).re = (a / b).re - (round (a / b).re : ℤ) := rfl
    have him : (a / b - q).im = (a / b).im - (round (a / b).im : ℤ) := rfl
    have h := roundedNormBound (a / b).re (a / b).im
    have hle : (a / b - q).norm ≤ 3 / 4 := by
      rw [QuadraticAlgebra.norm_def, hre, him]
      nlinarith only [h]
    exact lt_of_le_of_lt hle (by norm_num)
  have hs : 0 < b.norm := by
    change 0 < (toEisensteinRat w).norm
    rw [norm_toEisensteinRat]
    exact_mod_cast eisensteinNorm_pos hw
  have hz : toEisensteinRat (z - w * eisensteinQuotient z w) = b * (a / b - q) := by
    rw [map_sub, map_mul, mul_sub, mul_div_cancel₀ _ hb]
  have h : (toEisensteinRat (z - w * eisensteinQuotient z w)).norm < b.norm := by
    rw [hz, map_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hq hs
  change (toEisensteinRat (z - w * eisensteinQuotient z w)).norm < (toEisensteinRat w).norm at h
  rw [norm_toEisensteinRat, norm_toEisensteinRat] at h
  exact_mod_cast h

theorem natAbs_eisensteinRemainder_lt (z w : EisensteinInt) (hw : w ≠ 0) :
    (z - w * eisensteinQuotient z w).norm.natAbs < w.norm.natAbs := by
  have hn := eisensteinRemainder_small z w hw
  have hr := eisensteinNorm_nonneg (z - w * eisensteinQuotient z w)
  have hw' := eisensteinNorm_nonneg w
  omega

theorem eisensteinNorm_natAbs_mul_left (z w : EisensteinInt) (hw : w ≠ 0) :
    z.norm.natAbs ≤ (z * w).norm.natAbs := by
  rw [map_mul, Int.natAbs_mul]
  exact le_mul_of_one_le_right (Nat.zero_le _) (by have := eisensteinNorm_pos hw; omega)

local instance : EuclideanDomain EisensteinInt where
  __ := (inferInstance : CommRing EisensteinInt)
  __ := (inferInstance : Nontrivial EisensteinInt)
  quotient := eisensteinQuotient
  remainder z w := z - w * eisensteinQuotient z w
  quotient_zero := eisensteinQuotient_zero
  quotient_mul_add_remainder_eq z w := by ring
  r z w := z.norm.natAbs < w.norm.natAbs
  r_wellFounded := (measure fun z : EisensteinInt => z.norm.natAbs).wf
  remainder_lt := natAbs_eisensteinRemainder_lt
  mul_left_not_lt z w hw := not_lt_of_ge (eisensteinNorm_natAbs_mul_left z w hw)

theorem eisensteinIsUnit_iff (z : EisensteinInt) : IsUnit z ↔ z.norm = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have h := eisensteinNorm_nonneg z
  omega

theorem eisensteinNormOne (z : EisensteinInt) :
    z.norm = 1 ↔ (z.re, z.im) = (1, 0) ∨ (z.re, z.im) = (-1, 0) ∨
      (z.re, z.im) = (0, 1) ∨ (z.re, z.im) = (0, -1) ∨
      (z.re, z.im) = (1, -1) ∨ (z.re, z.im) = (-1, 1) := by
  have small (a : ℤ) (ha : a ^ 2 ≤ 2) : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! h
    · nlinarith [mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a - 2)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ a - 2)]
  obtain ⟨x, y⟩ := z
  constructor
  · intro hn
    obtain ⟨hx, hy⟩ := squareNormBounds (⟨x, y⟩ : EisensteinInt)
    rw [hn] at hx hy
    obtain ⟨hxl, hxu⟩ := small x (by simpa using hx)
    obtain ⟨hyl, hyu⟩ := small y (by simpa using hy)
    change (x, y) = (1, 0) ∨ (x, y) = (-1, 0) ∨ (x, y) = (0, 1) ∨
      (x, y) = (0, -1) ∨ (x, y) = (1, -1) ∨ (x, y) = (-1, 1)
    rw [eisensteinNorm] at hn
    change x ^ 2 + x * y + y ^ 2 = 1 at hn
    interval_cases x <;> interval_cases y
    all_goals norm_num at hn
    all_goals norm_num
  · simp only [Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rw [eisensteinNorm] <;> decide

theorem noInertRoot (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (u : ZMod p) :
    u ^ 2 + u + 1 ≠ 0 := by
  intro hu
  have hpPrime : p.Prime := Fact.out
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hcubed : u ^ 3 = 1 := by
    calc
      u ^ 3 = (u - 1) * (u ^ 2 + u + 1) + 1 := by ring
      _ = 1 := by rw [hu, mul_zero, zero_add]
  have huprime := ZMod.pow_card_sub_one_eq_one hu0
  rw [show p - 1 = 3 * (p / 3) + 1 by omega, pow_succ, pow_mul, hcubed, one_pow, one_mul] at huprime
  have hthree : (3 : ZMod p) = 0 := by rw [huprime] at hu; linear_combination hu
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h <;> omega

theorem inertNormDvd (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (z : EisensteinInt)
    (hn : (p : ℤ) ∣ z.norm) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  let x : ZMod p := z.re
  let y : ZMod p := z.im
  have hxy : x ^ 2 + x * y + y ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm p).mpr hn
    rw [eisensteinNorm] at h
    simpa only [x, y, Int.cast_add, Int.cast_mul, Int.cast_pow] using h
  have hy : y = 0 := by
    by_contra hy
    apply noInertRoot p hp (x / y)
    have h : y ^ 2 * ((x / y) ^ 2 + x / y + 1) = 0 := by
      field_simp [hy]
      linear_combination hxy
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hy)
  have hx : x = 0 := by simpa [hy] using hxy
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hx, (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hy⟩

theorem natCastDvd_iff_coords (p : ℕ) (z : EisensteinInt) :
    (p : EisensteinInt) ∣ z ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  change (algebraMap ℤ EisensteinInt (p : ℤ)) ∣ z ↔ _
  exact QuadraticAlgebra.algebraMap_dvd_iff

theorem natCast_dvd_norm {p : ℕ} {z : EisensteinInt} (h : (p : EisensteinInt) ∣ z) :
    (p : ℤ) ∣ z.norm := by
  obtain ⟨a, rfl⟩ := h
  rw [map_mul, QuadraticAlgebra.norm_natCast, pow_two]
  exact ⟨(p : ℤ) * a.norm, mul_assoc _ _ _⟩

theorem natCast_nonzero {p : ℕ} (hp : p ≠ 0) : (p : EisensteinInt) ≠ 0 := by
  intro he
  have hr : (p : ℤ) = 0 := congrArg QuadraticAlgebra.re he
  exact hp (by exact_mod_cast hr)

theorem natCast_not_unit {p : ℕ} (hp : 2 ≤ p) : ¬ IsUnit (p : EisensteinInt) := by
  rw [eisensteinIsUnit_iff, QuadraticAlgebra.norm_natCast]
  have h : (2 : ℤ) ≤ p := by exact_mod_cast hp
  intro hn
  nlinarith [mul_nonneg (by omega : 0 ≤ (p : ℤ)) (by omega : 0 ≤ (p : ℤ) - 2)]

theorem inertNatCast_prime (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Prime (p : EisensteinInt) := by
  have hprime : p.Prime := Fact.out
  refine ⟨natCast_nonzero hprime.ne_zero, natCast_not_unit hprime.two_le, fun a b hab => ?_⟩
  have hn := natCast_dvd_norm hab
  rw [map_mul] at hn
  rcases (Nat.prime_iff_prime_int.mp hprime).dvd_mul.mp hn with ha | hb
  · exact Or.inl ((natCastDvd_iff_coords p a).mpr (inertNormDvd p hp a ha))
  · exact Or.inr ((natCastDvd_iff_coords p b).mpr (inertNormDvd p hp b hb))

theorem prime_of_prime_norm {p : ℕ} {z : EisensteinInt} (hp : p.Prime)
    (hz : z.norm = (p : ℤ)) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · rw [eisensteinIsUnit_iff, hz]
    exact_mod_cast hp.ne_one
  · intro a b hab
    have hn := congrArg QuadraticAlgebra.norm hab
    rw [hz, map_mul] at hn
    rcases (Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit hn with ha | hb
    · exact Or.inl (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr ha)
    · exact Or.inr (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hb)

def ramifiedPrime : EisensteinInt := ⟨1, 1⟩

theorem eisensteinRamified_norm : ramifiedPrime.norm = 3 := by
  norm_num [ramifiedPrime, QuadraticAlgebra.norm_def]

theorem eisensteinRamified_prime : Prime ramifiedPrime :=
  prime_of_prime_norm (p := 3) (by decide) eisensteinRamified_norm

theorem eisensteinRamified_sq : ramifiedPrime ^ 2 = (3 : EisensteinInt) * ⟨0, 1⟩ := by
  ext <;> norm_num [pow_two, ramifiedPrime, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem exists_splitRoot (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ r : ZMod p, r ^ 2 - r + 1 = 0 := by
  have hthree : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    exact ⟨p / 3, by omega⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (hp := hthree) hdvd
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro he
    have he' : u = 1 := Units.ext he
    simp [he'] at hu
  have hupow : (u : ZMod p) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hu] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) h
  have hh : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination hupow
  refine ⟨-(u : ZMod p), ?_⟩
  have h := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hu1)
  linear_combination h

theorem splitNatCast_not_prime (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ¬ Prime (p : EisensteinInt) := by
  obtain ⟨r, hr⟩ := exists_splitRoot p hp
  let a : ℤ := r.val
  let x : EisensteinInt := ⟨-a, 1⟩
  let y : EisensteinInt := ⟨a - 1, 1⟩
  have ha : (a : ZMod p) = r := by
    change ((r.val : ℤ) : ZMod p) = r
    exact_mod_cast ZMod.natCast_zmod_val r
  have hxy : (p : EisensteinInt) ∣ x * y := by
    apply (natCastDvd_iff_coords p (x * y)).mpr
    have he : (x * y).re = -(a ^ 2 - a + 1) := by
      change (-a) * (a - 1) + (-1) * 1 * 1 = _
      ring
    have hi : (x * y).im = 0 := by
      change (-a) * 1 + 1 * (a - 1) + 1 * 1 * 1 = 0
      ring
    refine ⟨?_, by rw [hi]; exact dvd_zero _⟩
    rw [he, dvd_neg]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_one, ha] using hr
  intro hprime
  have hone : ¬ (p : ℤ) ∣ 1 := by
    intro hd
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mpr hd
    exact one_ne_zero (by simpa only [Int.cast_one] using he)
  rcases hprime.dvd_mul.mp hxy with hx | hy
  · exact hone ((natCastDvd_iff_coords p x).mp hx).2
  · exact hone ((natCastDvd_iff_coords p y).mp hy).2

theorem splitPrime_exists_norm (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ a : EisensteinInt, a.norm = (p : ℤ) := by
  have hprime : p.Prime := Fact.out
  have hnu := natCast_not_unit hprime.two_le
  have hni : ¬ Irreducible (p : EisensteinInt) := mt irreducible_iff_prime.mp (splitNatCast_not_prime p hp)
  have hfac : ∃ a b : EisensteinInt, (p : EisensteinInt) = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    simpa [irreducible_iff, hnu, not_forall, not_or] using hni
  obtain ⟨a, b, hab, hau, hbu⟩ := hfac
  have hn := congrArg (fun z : EisensteinInt => z.norm.natAbs) hab
  change ((p : EisensteinInt).norm).natAbs = (a * b).norm.natAbs at hn
  rw [QuadraticAlgebra.norm_natCast, map_mul, Int.natAbs_mul, Int.natAbs_pow] at hn
  have hNormProduct : a.norm.natAbs * b.norm.natAbs = p ^ 2 := by simpa using hn.symm
  have nonOne (z : EisensteinInt) (hz : ¬ IsUnit z) : z.norm.natAbs ≠ 1 := by
    intro he
    apply hz
    apply (eisensteinIsUnit_iff z).mpr
    have h := eisensteinNorm_nonneg z
    omega
  have ha := ((hprime.mul_eq_prime_sq_iff (nonOne a hau) (nonOne b hbu)).mp hNormProduct).1
  refine ⟨a, ?_⟩
  have h := eisensteinNorm_nonneg a
  omega

theorem splitNatCast_ne_zero_in_field {p q : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (hq : q.Prime) (hq' : q % 3 ≠ 1) : (q : ZMod p) ≠ 0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff q p).mp he
  rcases (Nat.dvd_prime hq).mp hd with hp' | hp'
  · exact (Fact.out : p.Prime).ne_one hp'
  · exact hq' (hp' ▸ hp)

theorem splitPrime_not_associated_star {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    {a : EisensteinInt} (ha : a.norm = (p : ℤ)) : ¬ Associated a (star a) := by
  intro haStar
  have hpPrime : p.Prime := Fact.out
  have hdiv : a ∣ a + star a := dvd_add dvd_rfl haStar.dvd
  rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star] at hdiv
  obtain ⟨b, hb⟩ := hdiv
  have hnorm := congrArg QuadraticAlgebra.norm hb
  rw [QuadraticAlgebra.norm_algebraMap, map_mul, ha] at hnorm
  have htdvd : (p : ℤ) ∣ a.trace :=
    ((Nat.prime_iff_prime_int.mp hpPrime).dvd_mul.mp ⟨b.norm, by simpa [pow_two] using hnorm⟩).elim id id
  let x : ZMod p := a.re
  let y : ZMod p := a.im
  have htz : 2 * x + y = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd a.trace p).mpr htdvd
    simpa [QuadraticAlgebra.trace_def, x, y] using h
  have hnz : x ^ 2 + x * y + y ^ 2 = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) ha
    rw [eisensteinNorm] at h
    simpa [x, y] using h
  have h2 : (2 : ZMod p) ≠ 0 :=
    splitNatCast_ne_zero_in_field (q := 2) hp (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 :=
    splitNatCast_ne_zero_in_field (q := 3) hp (by decide) (by decide)
  have hysq : (3 : ZMod p) * y ^ 2 = 0 := by linear_combination 4 * hnz - (2 * x + y) * htz
  have hy : y = 0 := by simpa [pow_two] using (mul_eq_zero.mp hysq).resolve_left h3
  have hx : x = 0 := by
    rw [hy, add_zero] at htz
    exact (mul_eq_zero.mp htz).resolve_left h2
  have hascalar : (p : EisensteinInt) ∣ a := (natCastDvd_iff_coords p _).mpr
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a.re p).mp hx, (ZMod.intCast_zmod_eq_zero_iff_dvd a.im p).mp hy⟩
  obtain ⟨c, hc⟩ := hascalar
  have hnc := congrArg QuadraticAlgebra.norm hc
  rw [ha, map_mul, QuadraticAlgebra.norm_natCast, pow_two, mul_assoc] at hnc
  have hpInt : (p : ℤ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
  have hc' : (1 : ℤ) = (p : ℤ) * c.norm := mul_left_cancel₀ hpInt (by simpa only [mul_one] using hnc)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mpr ⟨c.norm, hc'⟩
  exact one_ne_zero (by simpa only [Int.cast_one] using he)

theorem splitPrime_factors (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ a : EisensteinInt, Prime a ∧ Prime (star a) ∧ ¬ Associated a (star a) ∧
      (p : EisensteinInt) = a * star a ∧ a.norm = (p : ℤ) := by
  obtain ⟨a, ha⟩ := splitPrime_exists_norm p hp
  have hprime : p.Prime := Fact.out
  refine ⟨a, prime_of_prime_norm hprime ha, prime_of_prime_norm hprime ?_,
    splitPrime_not_associated_star hp ha, ?_, ha⟩
  · rwa [QuadraticAlgebra.norm_star]
  · rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ha]
    rfl

theorem eisensteinPrime_dvd_natPrime {a : EisensteinInt} (ha : Prime a) :
    ∃ p : ℕ, p.Prime ∧ a ∣ (p : EisensteinInt) := by
  have descend (n : ℕ) : n ≠ 0 → a ∣ (n : EisensteinInt) →
      ∃ p : ℕ, p.Prime ∧ a ∣ (p : EisensteinInt) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hd
      have hn1 : n ≠ 1 := by
        rintro rfl
        apply ha.not_isUnit
        apply isUnit_iff_dvd_one.mpr
        simpa using hd
      obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd hn1
      have hprod : a ∣ (p : EisensteinInt) * (m : EisensteinInt) := by
        simpa [hm] using hd
      rcases ha.dvd_mul.mp hprod with hpdiv | hmdiv
      · exact ⟨p, hp, hpdiv⟩
      · have hm0 : m ≠ 0 := fun he => hn (by simp [hm, he])
        have hmn : m < n := by
          rw [hm]
          simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
        exact ih m hmn hm0 hmdiv
  have haNorm := eisensteinNorm_pos ha.ne_zero
  have hcast : (a.norm.natAbs : ℤ) = a.norm := by
    rw [Int.natCast_natAbs, abs_of_nonneg (le_of_lt haNorm)]
  apply descend a.norm.natAbs (by omega)
  change a ∣ algebraMap ℤ EisensteinInt (a.norm.natAbs : ℤ)
  rw [hcast, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact dvd_mul_right _ _

theorem eisensteinPrime_classification {a : EisensteinInt} (ha : Prime a) :
    Associated a ramifiedPrime ∨
      (∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ Associated a (p : EisensteinInt)) ∨
      ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ ∃ q : EisensteinInt, q.norm = (p : ℤ) ∧ Associated a q := by
  obtain ⟨p, hp, hdiv⟩ := eisensteinPrime_dvd_natPrime ha
  have hpFact : Fact p.Prime := ⟨hp⟩
  rcases show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega with hz | hs | hi
  · have hp3 : p = 3 := by
      have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hz
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    subst p
    have hd : a ∣ ramifiedPrime ^ 2 := by
      rw [eisensteinRamified_sq]
      exact dvd_mul_of_dvd_left hdiv _
    rw [pow_two] at hd
    have hr := (ha.dvd_mul.mp hd).elim id id
    exact Or.inl ((ha.irreducible.dvd_irreducible_iff_associated eisensteinRamified_prime.irreducible).mp hr)
  · obtain ⟨q, hq, hstar, _, hpq, hnorm⟩ := @splitPrime_factors p hpFact hs
    rw [hpq] at hdiv
    rcases ha.dvd_mul.mp hdiv with hleft | hright
    · exact Or.inr (Or.inr ⟨p, hp, hs, q, hnorm,
        (ha.irreducible.dvd_irreducible_iff_associated hq.irreducible).mp hleft⟩)
    · exact Or.inr (Or.inr ⟨p, hp, hs, star q, (QuadraticAlgebra.norm_star q).trans hnorm,
        (ha.irreducible.dvd_irreducible_iff_associated hstar.irreducible).mp hright⟩)
  · exact Or.inr (Or.inl ⟨p, hp, hi,
      (ha.irreducible.dvd_irreducible_iff_associated (@inertNatCast_prime p hpFact hi).irreducible).mp hdiv⟩)

theorem eisensteinNorm_associated {a b : EisensteinInt} (h : Associated a b) : a.norm = b.norm := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, (eisensteinIsUnit_iff _).mp u.isUnit, mul_one]

abbrev EisensteinAssociates := Associates EisensteinInt

def associateNorm : EisensteinAssociates →* ℕ where
  toFun := Quotient.lift (fun z : EisensteinInt => z.norm.natAbs)
    (fun _ _ h => congrArg Int.natAbs (eisensteinNorm_associated h))
  map_one' := by
    change (QuadraticAlgebra.norm (1 : EisensteinInt)).natAbs = 1
    simp
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := Associates.mk_surjective a
    obtain ⟨b, rfl⟩ := Associates.mk_surjective b
    rw [Associates.mk_mul_mk]
    change (a * b).norm.natAbs = a.norm.natAbs * b.norm.natAbs
    rw [map_mul, Int.natAbs_mul]

@[simp] theorem associateNorm_mk (z : EisensteinInt) : associateNorm (Associates.mk z) = z.norm.natAbs := rfl

@[simp] theorem associateNorm_eq_zero (a : EisensteinAssociates) : associateNorm a = 0 ↔ a = 0 := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  rw [associateNorm_mk, Int.natAbs_eq_zero, eisensteinNorm_eq_zero_iff, Associates.mk_eq_zero]

@[simp] theorem associateNorm_eq_one (a : EisensteinAssociates) : associateNorm a = 1 ↔ a = 1 := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  rw [associateNorm_mk, ← Associates.isUnit_iff_eq_one, Associates.isUnit_mk, eisensteinIsUnit_iff]
  have h := eisensteinNorm_nonneg z
  omega

theorem associateNorm_mk_nat (n : ℕ) : associateNorm (Associates.mk (n : EisensteinInt)) = n ^ 2 := by
  rw [associateNorm_mk, QuadraticAlgebra.norm_natCast, Int.natAbs_pow]
  simp

theorem dvd_integer_of_associateNorm (a : EisensteinAssociates) :
    a ∣ Associates.mk (associateNorm a : EisensteinInt) := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  rw [Associates.mk_dvd_mk, associateNorm_mk]
  change z ∣ algebraMap ℤ EisensteinInt (z.norm.natAbs : ℤ)
  rw [Int.natCast_natAbs, abs_of_nonneg (eisensteinNorm_nonneg z),
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact dvd_mul_right _ _

abbrev RawNormFiber (n : ℕ) := {z : EisensteinInt // z.norm.natAbs = n}
abbrev AssociateNormFiber (n : ℕ) := {a : EisensteinAssociates // associateNorm a = n}

theorem rawNormFiber_finite (n : ℕ) : Finite (RawNormFiber n) := by
  let bound : ℤ := 2 * n + 1
  let interval := Icc (-bound) bound
  have coord_bound (i : ℤ) (hi : i ^ 2 ≤ 2 * (n : ℤ)) : i ∈ interval := by
    change i ∈ Icc (-bound) bound
    rw [mem_Icc]
    dsimp [bound]
    constructor <;> by_contra! h
    · nlinarith [mul_nonneg (by omega : 0 ≤ -i) (by omega : 0 ≤ -i - 1)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ i) (by omega : 0 ≤ i - 1)]
  let embed (z : RawNormFiber n) : interval × interval := by
    have hn : z.1.norm = (n : ℤ) := by
      have h := eisensteinNorm_nonneg z.1
      have hz := z.2
      omega
    have hre := (squareNormBounds z.1).1
    have him := (squareNormBounds z.1).2
    rw [hn] at hre him
    exact ⟨⟨z.1.re, coord_bound _ hre⟩, ⟨z.1.im, coord_bound _ him⟩⟩
  apply Finite.of_injective embed
  intro z w hz
  apply Subtype.ext
  apply QuadraticAlgebra.ext
  · exact congrArg (fun p : interval × interval => p.1.val) hz
  · exact congrArg (fun p : interval × interval => p.2.val) hz

def toAssociateNormFiber (n : ℕ) (z : RawNormFiber n) : AssociateNormFiber n :=
  ⟨Associates.mk z.1, z.2⟩

theorem toAssociateNormFiber_surjective (n : ℕ) : Function.Surjective (toAssociateNormFiber n) := by
  intro a
  obtain ⟨z, hz⟩ := Associates.mk_surjective a.1
  have h : z.norm.natAbs = n := by rw [← associateNorm_mk, hz, a.2]
  exact ⟨⟨z, h⟩, Subtype.ext hz⟩

theorem associateNormFiber_finite (n : ℕ) : Finite (AssociateNormFiber n) := by
  have := rawNormFiber_finite n
  exact Finite.of_surjective _ (toAssociateNormFiber_surjective n)

theorem isRelPrime_of_associateNorm_coprime {a b : EisensteinAssociates}
    (h : (associateNorm a).Coprime (associateNorm b)) : IsRelPrime a b := by
  intro d hda hdb
  have hd := Nat.dvd_gcd (map_dvd associateNorm hda) (map_dvd associateNorm hdb)
  rw [h.gcd_eq_one, Nat.dvd_one] at hd
  exact (Associates.isUnit_iff_eq_one d).mpr ((associateNorm_eq_one d).mp hd)

def multiplyNormFibers {m n : ℕ} (a : AssociateNormFiber m × AssociateNormFiber n) :
    AssociateNormFiber (m * n) := ⟨a.1.1 * a.2.1, by rw [map_mul, a.1.2, a.2.2]⟩

theorem multiplyNormFibers_bijective {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    Function.Bijective (multiplyNormFibers (m := m) (n := n)) := by
  constructor
  · intro ⟨a, b⟩ ⟨c, d⟩ he
    have habcd : a.1 * b.1 = c.1 * d.1 := congrArg Subtype.val he
    have hac : a.1 ∣ c.1 := by
      have hrel : IsRelPrime a.1 d.1 := isRelPrime_of_associateNorm_coprime (by rwa [a.2, d.2])
      exact hrel.dvd_of_dvd_mul_right (habcd ▸ dvd_mul_right _ _)
    have hca : c.1 ∣ a.1 := by
      have hrel : IsRelPrime c.1 b.1 := isRelPrime_of_associateNorm_coprime (by rwa [c.2, b.2])
      exact hrel.dvd_of_dvd_mul_right (habcd.symm ▸ dvd_mul_right _ _)
    have hacEq : a.1 = c.1 := le_antisymm hac hca
    have hc0 : c.1 ≠ 0 := by
      intro hc0
      have he := (associateNorm_eq_zero c.1).mpr hc0
      rw [c.2] at he
      omega
    rw [hacEq] at habcd
    exact Prod.ext (Subtype.ext hacEq) (Subtype.ext (mul_left_cancel₀ hc0 habcd))
  · intro a
    have hd := dvd_integer_of_associateNorm a.1
    rw [a.2, Nat.cast_mul, ← Associates.mk_mul_mk] at hd
    obtain ⟨x, y, hx, hy, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hx2 := map_dvd associateNorm hx
    have hy2 := map_dvd associateNorm hy
    rw [associateNorm_mk_nat] at hx2 hy2
    have hnorm : associateNorm x * associateNorm y = m * n := by
      rw [← map_mul, ← he, a.2]
    have hxm : associateNorm x ∣ m := by
      have hc : (associateNorm x).Coprime n := (h.pow_left 2).of_dvd_left hx2
      exact hc.dvd_of_dvd_mul_right (hnorm ▸ dvd_mul_right _ _)
    have hyn : associateNorm y ∣ n := by
      have hc : (associateNorm y).Coprime m := (h.symm.pow_left 2).of_dvd_left hy2
      exact hc.dvd_of_dvd_mul_left (hnorm ▸ dvd_mul_left _ _)
    have hxle := Nat.le_of_dvd hm hxm
    have hyle := Nat.le_of_dvd hn hyn
    have hpos : 0 < m * n := Nat.mul_pos hm hn
    have hxpos : 0 < associateNorm x := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hnorm
      omega
    have hypos : 0 < associateNorm y := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hnorm
      omega
    have hxe : associateNorm x = m := le_antisymm hxle (by
      by_contra! hlt
      have hltProd := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hypos) (Nat.mul_le_mul_left m hyle)
      omega)
    have hye : associateNorm y = n := le_antisymm hyle (by
      by_contra! hlt
      have hltProd := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hxpos) (Nat.mul_le_mul_right n hxle)
      omega)
    exact ⟨(⟨x, hxe⟩, ⟨y, hye⟩), Subtype.ext he.symm⟩

theorem associateNormFiber_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    Nat.card (AssociateNormFiber (m * n)) = Nat.card (AssociateNormFiber m) * Nat.card (AssociateNormFiber n) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (multiplyNormFibers_bijective hm hn h)).symm

def unitCoordinates : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

theorem isUnit_iff_mem_unitCoordinates (z : EisensteinInt) : IsUnit z ↔ (z.re, z.im) ∈ unitCoordinates := by
  rw [eisensteinIsUnit_iff, eisensteinNormOne]
  simp only [unitCoordinates, mem_insert, mem_singleton]

theorem eisensteinUnits_card : Nat.card (EisensteinIntˣ) = 6 := by
  let coords (u : EisensteinIntˣ) : ↥unitCoordinates :=
    ⟨((u : EisensteinInt).re, (u : EisensteinInt).im), (isUnit_iff_mem_unitCoordinates _).mp u.isUnit⟩
  have h : Function.Bijective coords := by
    constructor
    · intro u v huv
      apply Units.ext
      apply QuadraticAlgebra.ext
      · exact congrArg (fun z : ↥unitCoordinates => z.val.1) huv
      · exact congrArg (fun z : ↥unitCoordinates => z.val.2) huv
    · intro v
      let z : EisensteinInt := ⟨v.val.1, v.val.2⟩
      have hz := (isUnit_iff_mem_unitCoordinates z).mpr v.2
      obtain ⟨u, hu⟩ := hz
      refine ⟨u, Subtype.ext ?_⟩
      change ((u : EisensteinInt).re, (u : EisensteinInt).im) = v.val
      rw [hu]
  rw [Nat.card_congr (Equiv.ofBijective coords h), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

theorem rawNormFiber_card (n : ℕ) (hn : n ≠ 0) :
    Nat.card (RawNormFiber n) = 6 * Nat.card (AssociateNormFiber n) := by
  classical
  let rep (a : AssociateNormFiber n) : RawNormFiber n := Classical.choose (toAssociateNormFiber_surjective n a)
  have hrep (a : AssociateNormFiber n) : Associates.mk (rep a).val = a.val :=
    congrArg Subtype.val (Classical.choose_spec (toAssociateNormFiber_surjective n a))
  let mulUnit (z : AssociateNormFiber n × EisensteinIntˣ) : RawNormFiber n :=
    ⟨(rep z.1).val * (z.2 : EisensteinInt), by
      rw [map_mul, (eisensteinIsUnit_iff _).mp z.2.isUnit, mul_one]
      exact (rep z.1).property⟩
  have hclass (a : AssociateNormFiber n) (u : EisensteinIntˣ) :
      Associates.mk (mulUnit (a, u)).val = a.val := by
    rw [← hrep a]
    exact (Associates.mk_eq_mk_iff_associated.mpr ⟨u, rfl⟩).symm
  have h : Function.Bijective mulUnit := by
    constructor
    · intro ⟨a, u⟩ ⟨b, v⟩ hh
      have he := congrArg (fun z : RawNormFiber n => Associates.mk z.val) hh
      change Associates.mk (mulUnit (a, u)).val = Associates.mk (mulUnit (b, v)).val at he
      rw [hclass a u, hclass b v] at he
      have hab : a = b := Subtype.ext he
      subst b
      have hz : (rep a).val ≠ 0 := by
        intro hz
        have hr := (rep a).property
        rw [hz, QuadraticAlgebra.norm_zero] at hr
        exact hn hr.symm
      have hm : (rep a).val * (u : EisensteinInt) = (rep a).val * (v : EisensteinInt) := congrArg Subtype.val hh
      exact Prod.ext rfl (Units.ext (mul_left_cancel₀ hz hm))
    · intro z
      let a := toAssociateNormFiber n z
      obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp (hrep a)
      exact ⟨(a, u), Subtype.ext hu⟩
  rw [Nat.card_congr (Equiv.ofBijective mulUnit h).symm, Nat.card_prod, eisensteinUnits_card, mul_comm]

theorem associate_eq_pow_of_dvd {a p : EisensteinAssociates} (hp : Prime p) {k : ℕ} (h : a ∣ p ^ k) :
    ∃ j ≤ k, a = p ^ j := by
  obtain ⟨j, hj, he⟩ := (dvd_prime_pow hp k).mp h
  exact ⟨j, hj, le_antisymm he.dvd he.symm.dvd⟩

theorem associateNormFiber_one : Nat.card (AssociateNormFiber 1) = 1 := by
  let a : AssociateNormFiber 1 := ⟨1, map_one _⟩
  have : Unique (AssociateNormFiber 1) := ⟨⟨a⟩, fun b => Subtype.ext ((associateNorm_eq_one _).mp b.2)⟩
  exact Nat.card_unique

theorem associateNormFiber_ramified (k : ℕ) : Nat.card (AssociateNormFiber (3 ^ k)) = 1 := by
  let q := Associates.mk ramifiedPrime
  have hq : Prime q := Associates.prime_mk.mpr eisensteinRamified_prime
  have hnorm : associateNorm q = 3 := by
    change ramifiedPrime.norm.natAbs = 3
    simp [eisensteinRamified_norm]
  have hunit : Associates.mk (⟨0, 1⟩ : EisensteinInt) = 1 := by
    apply (Associates.isUnit_iff_eq_one _).mp
    apply Associates.isUnit_mk.mpr
    apply (eisensteinIsUnit_iff _).mpr
    norm_num [QuadraticAlgebra.norm_def]
  have hsq : q ^ 2 = Associates.mk (3 : EisensteinInt) := by
    change Associates.mk ramifiedPrime ^ 2 = _
    rw [← Associates.mk_pow, eisensteinRamified_sq, ← Associates.mk_mul_mk, hunit, mul_one]
  let a : AssociateNormFiber (3 ^ k) := ⟨q ^ k, by rw [map_pow, hnorm]⟩
  have : Unique (AssociateNormFiber (3 ^ k)) := ⟨⟨a⟩, fun b => ?_⟩
  · exact Nat.card_unique
  · have hd := dvd_integer_of_associateNorm b.val
    have hsq' : Associates.mk ((3 : ℕ) : EisensteinInt) = q ^ 2 := by
      simpa only [Nat.cast_ofNat] using hsq.symm
    rw [b.property, Nat.cast_pow, Associates.mk_pow, hsq', ← pow_mul] at hd
    obtain ⟨j, _, hj⟩ := associate_eq_pow_of_dvd hq hd
    have h := b.property
    rw [hj, map_pow, hnorm] at h
    have hpow : j = k := Nat.pow_right_injective (by decide : 2 ≤ 3) h
    apply Subtype.ext
    change b.val = q ^ k
    rw [hj, hpow]

theorem associateNormFiber_inert (p k : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Nat.card (AssociateNormFiber (p ^ k)) = if k % 2 = 0 then 1 else 0 := by
  let q := Associates.mk (p : EisensteinInt)
  have hq : Prime q := Associates.prime_mk.mpr (inertNatCast_prime p hp)
  have hnorm : associateNorm q = p ^ 2 := associateNorm_mk_nat p
  have hprime : p.Prime := Fact.out
  have classify (a : AssociateNormFiber (p ^ k)) : ∃ j, a.val = q ^ j ∧ 2 * j = k := by
    have hd := dvd_integer_of_associateNorm a.val
    rw [a.property, Nat.cast_pow, Associates.mk_pow] at hd
    obtain ⟨j, _, hj⟩ := associate_eq_pow_of_dvd hq hd
    have h := a.property
    rw [hj, map_pow, hnorm, ← pow_mul] at h
    exact ⟨j, hj, Nat.pow_right_injective hprime.two_le h⟩
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    let a : AssociateNormFiber (p ^ k) := ⟨q ^ (k / 2), by
      rw [map_pow, hnorm, ← pow_mul, show 2 * (k / 2) = k by omega]⟩
    have : Unique (AssociateNormFiber (p ^ k)) := ⟨⟨a⟩, fun b => ?_⟩
    · exact Nat.card_unique
    · obtain ⟨j, hj, h⟩ := classify b
      have he : j = k / 2 := by omega
      apply Subtype.ext
      change b.val = q ^ (k / 2)
      rw [hj, he]
  · refine (if_neg hk).symm ▸ Nat.card_eq_zero.mpr (Or.inl ⟨fun a => ?_⟩)
    obtain ⟨j, _, h⟩ := classify a
    omega

theorem isRelPrime_powers {a b : EisensteinAssociates} (h : IsRelPrime a b) (i j : ℕ) :
    IsRelPrime (a ^ i) (b ^ j) := by
  have right (j : ℕ) : IsRelPrime a (b ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using isRelPrime_one_right (x := a)
    | succ j ih => rw [pow_succ]; exact ih.mul_right h
  induction i with
  | zero => simpa only [pow_zero] using isRelPrime_one_left (x := b ^ j)
  | succ i ih => rw [pow_succ]; exact ih.mul_left (right j)

theorem associateNormFiber_split (p k : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    Nat.card (AssociateNormFiber (p ^ k)) = k + 1 := by
  obtain ⟨q, hq, hbar, hdistinct, hfac, hqNorm⟩ := splitPrime_factors p hp
  let a := Associates.mk q
  let b := Associates.mk (star q)
  have ha : Prime a := Associates.prime_mk.mpr hq
  have hb : Prime b := Associates.prime_mk.mpr hbar
  have hna : associateNorm a = p := by simp [a, hqNorm]
  have hnb : associateNorm b = p := by simp [b, QuadraticAlgebra.norm_star, hqNorm]
  have hab : IsRelPrime a b := by
    apply ha.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hd
    have he := (ha.irreducible.dvd_irreducible_iff_associated hb.irreducible).mp hd
    exact hdistinct (Associates.mk_eq_mk_iff_associated.mp (le_antisymm he.dvd he.symm.dvd))
  let build (i : Fin (k + 1)) : AssociateNormFiber (p ^ k) :=
    ⟨a ^ i.val * b ^ (k - i.val), by
      rw [map_mul, map_pow, map_pow, hna, hnb, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ k)]⟩
  have hbuild : Function.Bijective build := by
    constructor
    · intro i j hh
      have he : a ^ i.val * b ^ (k - i.val) = a ^ j.val * b ^ (k - j.val) := congrArg Subtype.val hh
      have exponentLE {r s t u : ℕ} (h : a ^ r * b ^ s = a ^ t * b ^ u) : r ≤ t := by
        have hd : a ^ r ∣ a ^ t * b ^ u := h ▸ dvd_mul_right _ _
        exact (pow_dvd_pow_iff ha.ne_zero ha.not_isUnit).mp ((isRelPrime_powers hab r u).dvd_of_dvd_mul_right hd)
      exact Fin.ext (le_antisymm (exponentLE he) (exponentLE he.symm))
    · intro z
      have hd := dvd_integer_of_associateNorm z.val
      rw [z.property, Nat.cast_pow, Associates.mk_pow, hfac, ← Associates.mk_mul_mk, mul_pow] at hd
      obtain ⟨x, y, hx, hy, hz⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      obtain ⟨i, hi, hxi⟩ := associate_eq_pow_of_dvd ha hx
      obtain ⟨j, _, hyj⟩ := associate_eq_pow_of_dvd hb hy
      have h := z.property
      rw [hz, hxi, hyj, map_mul, map_pow, map_pow, hna, hnb, ← pow_add] at h
      have hprime : p.Prime := Fact.out
      have hij : i + j = k := Nat.pow_right_injective hprime.two_le h
      have hj : k - i = j := by omega
      refine ⟨⟨i, by omega⟩, Subtype.ext ?_⟩
      change a ^ i * b ^ (k - i) = z.val
      rw [hj, hz, hxi, hyj]
  rw [← Nat.card_congr (Equiv.ofBijective build hbuild), Nat.card_fin]

def chiThreeValue (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem chiThreeValue_mod (n : ℕ) : chiThreeValue (n % 3) = chiThreeValue n := by
  simp [chiThreeValue]

def chiThree : ℕ →* ℤ where
  toFun := chiThreeValue
  map_one' := by decide
  map_mul' m n := by
    have h : chiThreeValue (m * n) = chiThreeValue (m % 3 * (n % 3)) := by
      unfold chiThreeValue
      rw [Nat.mul_mod m n 3]
    rw [h, ← chiThreeValue_mod m, ← chiThreeValue_mod n]
    rcases show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega with hm | hm | hm <;>
      rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with hn | hn | hn <;>
      rw [hm, hn] <;> decide

def chiThreeArithmetic : ArithmeticFunction ℤ := ⟨chiThree, by decide⟩

theorem chiThreeArithmetic_multiplicative : chiThreeArithmetic.IsMultiplicative :=
  ⟨map_one chiThree, fun _ => map_mul chiThree _ _⟩

open scoped ArithmeticFunction.zeta

def chiThreeDivisorSum : ArithmeticFunction ℤ := (↑ζ : ArithmeticFunction ℤ) * chiThreeArithmetic

theorem chiThreeDivisorSum_apply (n : ℕ) : chiThreeDivisorSum n = ∑ d ∈ n.divisors, chiThree d :=
  ArithmeticFunction.coe_zeta_mul_apply

theorem chiThreeDivisorSum_multiplicative : chiThreeDivisorSum.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul chiThreeArithmetic_multiplicative

noncomputable def associateCounts : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (Nat.card (AssociateNormFiber n) : ℤ), by simp⟩

theorem associateCounts_apply {n : ℕ} (hn : n ≠ 0) :
    associateCounts n = (Nat.card (AssociateNormFiber n) : ℤ) := if_neg hn

theorem associateCounts_multiplicative : associateCounts.IsMultiplicative := by
  constructor
  · rw [associateCounts_apply (by decide), associateNormFiber_one, Nat.cast_one]
  · intro m n h
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [associateCounts_apply (mul_ne_zero hm hn), associateCounts_apply hm, associateCounts_apply hn,
      associateNormFiber_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) h, Nat.cast_mul]

theorem negOne_pow_modTwo (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : k % 2 = 0
    · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
    · simp [hk, show (k + 1) % 2 = 0 by omega]

theorem alternating_range_sum (k : ℕ) :
    (∑ i ∈ range (k + 1), (-1 : ℤ) ^ i) = if k % 2 = 0 then 1 else 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, ih, negOne_pow_modTwo]
    by_cases hk : k % 2 = 0
    · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
    · simp [hk, show (k + 1) % 2 = 0 by omega]

theorem zero_pow_range_sum (k : ℕ) : (∑ i ∈ range (k + 1), (0 : ℤ) ^ i) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp

theorem associateCounts_eq_chiThreeDivisorSum : associateCounts = chiThreeDivisorSum := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ associateCounts_multiplicative _
    chiThreeDivisorSum_multiplicative).mpr
  intro p k hp
  have hpFact : Fact p.Prime := ⟨hp⟩
  rw [associateCounts_apply (pow_ne_zero _ hp.ne_zero), chiThreeDivisorSum_apply,
    Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk, map_pow]
  rcases show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega with h | h | h
  · have hp3 : p = 3 := by
      have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    subst p
    rw [associateNormFiber_ramified, show chiThree 3 = 0 by decide, zero_pow_range_sum]
    rfl
  · have hc : chiThree p = 1 := by simp [chiThree, chiThreeValue, h]
    rw [@associateNormFiber_split p k hpFact h, hc]
    simp
  · have hc : chiThree p = -1 := by simp [chiThree, chiThreeValue, h]
    rw [@associateNormFiber_inert p k hpFact h, hc, alternating_range_sum]
    split <;> rfl

theorem rawNormFiber_divisorSum {n : ℕ} (hn : n ≠ 0) :
    (Nat.card (RawNormFiber n) : ℤ) = 6 * ∑ d ∈ n.divisors, chiThree d := by
  rw [rawNormFiber_card n hn, Nat.cast_mul, ← associateCounts_apply hn, associateCounts_eq_chiThreeDivisorSum,
    chiThreeDivisorSum_apply]
  rfl

theorem weightedDivisorFloorSum (n : ℕ) (w : ℕ → ℤ) :
    (∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, w d) =
      ∑ d ∈ Icc 1 n, (n / d : ℕ) * w d := by
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ m then w d else 0 := by
      apply sum_congr rfl
      intro m hm
      rw [← sum_filter]
      congr 1
      ext d
      obtain ⟨hmpos, hmn⟩ := mem_Icc.mp hm
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hdm, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdm hmpos, (Nat.le_of_dvd hmpos hdm).trans hmn⟩, hdm⟩
      · rintro ⟨_, hdm⟩
        exact ⟨hdm, by omega⟩
    _ = ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 n, if d ∣ m then w d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hIcc : (Icc 1 n).filter (d ∣ ·) = (range n.succ).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
        ext m
        simp only [mem_filter, mem_Icc, mem_range]
        omega
      rw [hIcc, Nat.card_multiples']

theorem floor_sum_residue (n r : ℕ) (hr : 0 < r) (hr₃ : r < 3) :
    (∑ d ∈ (Icc 1 n).filter (fun d => d % 3 = r), ((n / d : ℕ) : ℤ)) =
      ∑ k ∈ range (n + 1), ((n / (3 * k + r) : ℕ) : ℤ) := by
  let selected := (range (n + 1)).filter (fun k => 3 * k + r ≤ n)
  calc
    _ = ∑ k ∈ selected, ((n / (3 * k + r) : ℕ) : ℤ) := by
      refine sum_bij (fun d _ => d / 3) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [selected, mem_filter, mem_Icc, mem_range] at hd ⊢
        omega
      · intro d hd e he hdEq
        simp only [mem_filter, mem_Icc] at hd he
        omega
      · intro k hk
        simp only [selected, mem_filter, mem_range] at hk
        refine ⟨3 * k + r, ?_, by omega⟩
        simp only [mem_filter, mem_Icc]
        omega
      · intro d hd
        simp only [mem_filter, mem_Icc] at hd
        rw [show 3 * (d / 3) + r = d by omega]
    _ = _ := by
      rw [show selected = (range (n + 1)).filter (fun k => 3 * k + r ≤ n) by rfl, sum_filter]
      apply sum_congr rfl
      intro k _
      split
      · rfl
      · rename_i h
        simp [Nat.div_eq_of_lt (by omega : n < 3 * k + r)]

theorem chiThree_floor_reindex (n : ℕ) :
    (∑ d ∈ Icc 1 n, (n / d : ℕ) * chiThree d) =
      ∑ k ∈ range (n + 1), (((n / (3 * k + 1) : ℕ) : ℤ) - ((n / (3 * k + 2) : ℕ) : ℤ)) := by
  have hterm (d : ℕ) : (n / d : ℕ) * chiThree d =
      (if d % 3 = 1 then ((n / d : ℕ) : ℤ) else 0) - (if d % 3 = 2 then ((n / d : ℕ) : ℤ) else 0) := by
    rcases show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega with h | h | h <;>
      simp [chiThree, chiThreeValue, h]
  simp_rw [hterm]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, floor_sum_residue n 1 (by decide) (by decide),
    floor_sum_residue n 2 (by decide) (by decide), ← sum_sub_distrib]

abbrev NormBall (n : ℕ) := {z : EisensteinInt // z.norm.natAbs ≤ n}

def normBallEquivSigma (n : ℕ) : NormBall n ≃ (Σ k : ↥(range (n + 1)), RawNormFiber k) where
  toFun z := ⟨⟨z.val.norm.natAbs, mem_range.mpr (by have h := z.property; omega)⟩, ⟨z.val, rfl⟩⟩
  invFun z := ⟨z.2.val, by
    rw [z.2.property]
    exact Nat.lt_succ_iff.mp (mem_range.mp z.1.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨z, hz⟩⟩
    change z.norm.natAbs = k at hz
    subst k
    rfl

theorem normBall_card_sum (n : ℕ) :
    Nat.card (NormBall n) = ∑ k ∈ range (n + 1), Nat.card (RawNormFiber k) := by
  let _ (k : ↥(range (n + 1))) : Finite (RawNormFiber k) := rawNormFiber_finite k
  rw [Nat.card_congr (normBallEquivSigma n), Nat.card_sigma]
  exact sum_coe_sort (range (n + 1)) (fun k : ℕ => Nat.card (RawNormFiber k))

theorem rawNormFiber_card_zero : Nat.card (RawNormFiber 0) = 1 := by
  let a : RawNormFiber 0 := ⟨0, by simp⟩
  have : Unique (RawNormFiber 0) := ⟨⟨a⟩, fun b => by
    apply Subtype.ext
    change b.val = 0
    exact (eisensteinNorm_eq_zero_iff b.val).mp (Int.natAbs_eq_zero.mp b.property)⟩
  exact Nat.card_unique

theorem normBall_card (n : ℕ) :
    (Nat.card (NormBall n) : ℤ) = 1 + 6 * ∑ k ∈ range (n + 1),
      (((n / (3 * k + 1) : ℕ) : ℤ) - ((n / (3 * k + 2) : ℕ) : ℤ)) := by
  have hrange : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hcard : Nat.card (NormBall n) = 1 + ∑ k ∈ Icc 1 n, Nat.card (RawNormFiber k) := by
    rw [normBall_card_sum, hrange, sum_insert (by simp), rawNormFiber_card_zero]
  rw [hcard, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hsum : (∑ k ∈ Icc 1 n, (Nat.card (RawNormFiber k) : ℤ)) =
      ∑ k ∈ Icc 1 n, 6 * ∑ d ∈ k.divisors, chiThree d := by
    apply sum_congr rfl
    intro k hk
    exact rawNormFiber_divisorSum (by have := (mem_Icc.mp hk).1; omega)
  rw [hsum, ← mul_sum, weightedDivisorFloorSum n chiThree, chiThree_floor_reindex]

def latticePairEquivNormBall (n : ℕ) :
    {z : ℤ × ℤ // z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ (n : ℤ)} ≃ NormBall n := by
  let e : (ℤ × ℤ) ≃ EisensteinInt := (QuadraticAlgebra.equivProd (-1) 1).symm
  exact e.subtypeEquiv (fun z => by
    have h := eisensteinNorm (e z)
    change (e z).norm = z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 at h
    have hn := eisensteinNorm_nonneg (e z)
    rw [← h]
    omega)

theorem latticePair_card (n : ℕ) :
    ((Set.ncard {z : ℤ × ℤ | z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ (n : ℤ)}) : ℤ) =
      1 + 6 * ∑ k ∈ range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℤ) - ((n / (3 * k + 2) : ℕ) : ℤ)) := by
  let s : Set (ℤ × ℤ) := {z | z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ (n : ℤ)}
  change (s.ncard : ℤ) = _
  have h : s.ncard = Nat.card (NormBall n) := Nat.card_congr (latticePairEquivNormBall n)
  rw [h, normBall_card]

theorem latticePair_card_real (n : ℕ) :
    ((Set.ncard {z : ℤ × ℤ | z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ (n : ℤ)}) : ℝ) =
      1 + 6 * ∑ k ∈ range (n + 1),
        (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ)) := by
  exact_mod_cast latticePair_card n

end OMA.EisensteinDivisor

theorem OMA.solution : OMA.R_oeis_a038589_R2.H1 := by
  intro n
  exact OMA.EisensteinDivisor.latticePair_card_real n
