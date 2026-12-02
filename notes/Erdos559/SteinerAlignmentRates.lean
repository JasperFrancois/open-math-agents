import notes.Erdos559.SteinerAlignmentCount
import notes.Erdos559.SteinerDensifierRed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Quantitative alignment in Claim 6

The finite incidence count gives the common support. This file checks a
binomial estimate with explicit slack for rounding. The resulting fraction
is at least the fraction used by the paper and the red-density proof.
-/

open Finset
open scoped Classical

namespace SteinerAlignmentRates
open SteinerAlignmentCount

private theorem lower_choose (n : ℕ) {x : ℝ} (hx : 0≤x)
    (floor : x ≤ ((n+1-21 : ℕ):ℝ)) :
    x^21/(Nat.factorial 21:ℝ) ≤ (n.choose 21:ℝ) := by
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx floor 21) (by positivity))
  exact Nat.pow_le_choose 21 n

theorem quota (q d t b bad : ℕ) {β fraction : ℝ} (βp : 0<β)
    (smallLambda : fraction ≤ ((q:ℝ)*β^2/168)^21)
    (qBig : 42≤q) (dFloor : β*t ≤ (d:ℝ)+1) (tBig : 42≤β*t)
    (miss : (bad:ℝ) ≤ (β*t/2)^21/(2*(Nat.factorial 21:ℝ)))
    (hits : β*b ≤ 1) :
    fraction*(t.choose 21:ℝ)*(b:ℝ)^21 ≤ (q.choose 21:ℝ)*((d.choose 21-bad:ℕ):ℝ) := by
  let F : ℝ := Nat.factorial 21
  let P : ℝ := (q:ℝ)/2
  let Q : ℝ := β*t/2
  have Fp : 0<F := by dsimp [F]; positivity
  have P0 : 0≤P := by dsimp [P]; positivity
  have Q0 : 0≤Q := by dsimp [Q]; positivity
  have qfloor : P ≤ ((q+1-21:ℕ):ℝ) := by
    have qs : (42:ℝ)≤q := by exact_mod_cast qBig
    rw [Nat.cast_sub (by omega),Nat.cast_add]
    norm_num
    dsimp [P]
    linarith
  have dfloor : Q ≤ ((d+1-21:ℕ):ℝ) := by
    have ds : (41:ℝ)≤d := by linarith only [dFloor,tBig]
    have big : 21 ≤ d+1 := by exact_mod_cast (show (21:ℝ)≤((d+1:ℕ):ℝ) by push_cast; linarith)
    rw [Nat.cast_sub big,Nat.cast_add]
    norm_num
    dsimp [Q]
    linarith only [dFloor,tBig]
  have qb : P^21/F ≤ (q.choose 21:ℝ) := lower_choose q P0 qfloor
  have db : Q^21/F ≤ (d.choose 21:ℝ) := lower_choose d Q0 dfloor
  have quarter : Q^21/(2*F) ≤ Q^21/F :=
    div_le_div_of_nonneg_left (by positivity) Fp (by linarith)
  have miss' : (bad:ℝ)≤Q^21/(2*F) := miss
  have badle : bad≤d.choose 21 := by exact_mod_cast miss'.trans (quarter.trans db)
  have partialBound : Q^21/(2*F) ≤ ((d.choose 21-bad:ℕ):ℝ) := by
    rw [Nat.cast_sub badle]
    have twice : Q^21/F = 2*(Q^21/(2*F)) := by ring
    rw [twice] at db
    linarith only [miss',db]
  have upperT : (t.choose 21:ℝ) ≤ (t:ℝ)^21/F := Nat.choose_le_pow_div _ _
  have upperB : (b:ℝ) ≤ 1/β := (le_div_iff₀ βp).mpr (by simpa only [mul_comm] using hits)
  have upperPow := pow_le_pow_left₀ (show 0≤(b:ℝ) by positivity) upperB 21
  have fixed : 2*F ≤ (42:ℝ)^21 := by
    dsimp only [F]
    exact_mod_cast (show 2*Nat.factorial 21 ≤ 42^21 by decide)
  have mag : ((q:ℝ)*β^2/168)*(t:ℝ)*(1/β) = P*Q/42 := by
    dsimp only [P,Q]
    field_simp [βp.ne']
    ring
  calc
    _ ≤ (((q:ℝ)*β^2/168)^21)*((t:ℝ)^21/F)*(1/β)^21 := by
      exact mul_le_mul (mul_le_mul smallLambda upperT (by positivity) (by positivity))
        upperPow (by positivity) (by positivity)
    _ = ((((q:ℝ)*β^2/168)*(t:ℝ)*(1/β))^21)/F := by
      rw [mul_pow,mul_pow]
      ring
    _ = ((P*Q)^21)/((42:ℝ)^21*F) := by rw [mag,div_pow,div_div]
    _ ≤ ((P*Q)^21)/((2*F)*F) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right fixed Fp.le)
    _ = (P^21/F)*(Q^21/(2*F)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul qb partialBound (by positivity) (by positivity)

theorem paper_le {q : ℕ} {γ α β : ℝ} (αp : 0<α) (βp : 0<β)
    (ratio : γ=3*α*β) :
    SteinerDensifierRed.paperLambda q γ α ≤ ((q:ℝ)*β^2/168)^21 := by
  unfold SteinerDensifierRed.paperLambda
  have base : (q:ℝ)*γ^2/(800*α^2*Real.exp 1) = ((q:ℝ)*β^2)/(800*Real.exp 1/9) := by
    rw [ratio]
    field_simp [αp.ne',(Real.exp_pos 1).ne']
    ring
  have large : (168:ℝ)≤800*Real.exp 1/9 := by nlinarith only [Real.exp_one_gt_d9]
  rw [base]
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) large

noncomputable def exceptional (T : Finset V) (good : Finset (Finset V)) :
    Finset (Finset V) := T.powersetCard 21 \ good

noncomputable def incident (Q : Finset J) (allowed : J → Finset V) (x : V) :
    Finset J := Q.filter fun j => x∈allowed j

noncomputable def niceLayers {I J V : Type*} (L : Finset I)
    (Q : I → Finset J) (allowed : I → J → Finset V)
    (good : Finset (Finset V)) (S : Finset V) : Finset I :=
  L.filter fun i => S∈nice (allowed i) (Q i) 21 good

theorem witnesses {I J V : Type*} (L : Finset I)
    (Q : I → Finset J) (allowed : I → J → Finset V)
    (good : Finset (Finset V)) (S : Finset V) {i : I} (hi : i∈niceLayers L Q allowed good S) :
    ∃ E∈(Q i).powersetCard 21, Aligned (allowed i) E S :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2

theorem claim6 {I J V : Type*} (L : Finset I) (T : Finset V) (good : Finset (Finset V))
    (Q : I → Finset J) (allowed : I → J → Finset V) (q d b z : ℕ)
    (nonempty : good.Nonempty) (valid : good ⊆ T.powersetCard 21)
    (major : z ≤ 2*L.card) (qb : 42≤q) (bp : 0<b)
    {α β γ : ℝ} (αp : 0<α) (βp : 0<β) (ratio : γ=3*α*β)
    (dFloor : β*T.card ≤ (d:ℝ)+1) (tBig : 42≤β*T.card) (cap : β*b≤1)
    (miss : (((exceptional T good).card):ℝ) ≤
      (β*T.card/2)^21/(2*(Nat.factorial 21:ℝ)))
    (classes : ∀ i∈L, q≤(Q i).card)
    (sub : ∀ i∈L, ∀ j∈Q i, allowed i j ⊆ T)
    (frequent : ∀ i∈L, ∀ j∈Q i, d≤(allowed i j).card)
    (hits : ∀ i∈L, ∀ x∈T, (incident (Q i) (allowed i) x).card≤b) :
    ∃ S∈good, SteinerDensifierRed.paperLambda q γ α*(z:ℝ)/2 ≤
      ((niceLayers L Q allowed good S).card:ℝ) := by
  let fraction := SteinerDensifierRed.paperLambda q γ α
  have fraction0 : 0≤fraction := by dsimp [fraction,SteinerDensifierRed.paperLambda]; positivity
  obtain ⟨S,hs,total⟩ := common L T good Q allowed 21 q d b nonempty valid classes sub frequent hits
  refine ⟨S,hs,?_⟩
  let Z := (niceLayers L Q allowed good S).card
  let den : ℝ := (T.card.choose 21:ℝ)*(b:ℝ)^21
  obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp (valid hs)
  have denp : 0<den := by
    have tch : 0<T.card.choose 21 := Nat.choose_pos (sz ▸ Finset.card_le_card inc)
    dsimp [den]
    positivity
  have key := quota q d T.card b (exceptional T good).card βp
    (paper_le αp βp ratio) qb dFloor tBig miss cap
  have comparison : (L.card:ℝ)*fraction*den ≤ (Z:ℝ)*den := calc
    _ = (L.card:ℝ)*(fraction*(T.card.choose 21:ℝ)*(b:ℝ)^21) := by dsimp [den]; ring
    _ ≤ (L.card:ℝ)*((q.choose 21:ℝ)*((d.choose 21-(exceptional T good).card:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [show (Z:ℝ)*den = (T.card.choose 21:ℝ)*(b:ℝ)^21*(Z:ℝ) by dsimp [den]; ring]
      exact_mod_cast total
  have final := (mul_le_mul_iff_of_pos_right denp).mp comparison
  have big : (z:ℝ) ≤ 2*L.card := by exact_mod_cast major
  nlinarith only [final,mul_le_mul_of_nonneg_right big fraction0]

end SteinerAlignmentRates
