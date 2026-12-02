import notes.Erdos559.SteinerReserveGraph
import notes.Erdos559.SteinerCycleArms
import notes.Erdos559.SteinerRegularTrimming

/-!
# Upper cut tails for expansion along a sparse cycle

A disjoint cut sees each unordered edge at most once. Unit weights
therefore suffice to bound the number of edges from a growing arm to
a small target in the ambient Bernoulli graph.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerArmExpansionEvent

variable {V : Type*}

theorem orientations_le_one (U W : Finset V) (apart : Disjoint U W) (e : Sym2 V) :
    (SteinerReserveGraph.orientations U W e).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xPair,xEdge⟩ := Finset.mem_filter.mp hx
  obtain ⟨yPair,yEdge⟩ := Finset.mem_filter.mp hy
  rcases Sym2.eq_iff.mp (xEdge.trans yEdge.symm) with same | swap
  · exact Prod.ext same.1 same.2
  · have xU := (Finset.mem_product.mp xPair).1
    have yW := (Finset.mem_product.mp yPair).2
    exact (Finset.disjoint_left.mp apart xU (swap.1.symm ▸ yW)).elim

/-- A fixed disjoint cut has the ordinary upper tail with any upper
bound on its number of eligible edges. -/
theorem cut_tail (E : Finset (Sym2 V)) (U W : Finset V) (apart : Disjoint U W)
    {p M : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (M0 : 0 ≤ M)
    (room : (U.card : ℝ)*W.card ≤ M) :
    eventMass E p (fun A => 2*p*M ≤ (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ)) ≤
      Real.exp (-(p*M)/6) := by
  let w (e : Sym2 V) := ((SteinerReserveGraph.orientations U W e).card : ℝ)
  have perEdge (e : Sym2 V) (_ : e ∈ E) : 0 ≤ w e ∧ w e ≤ 1 := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    change ((SteinerReserveGraph.orientations U W e).card : ℝ) ≤ 1
    exact_mod_cast orientations_le_one U W apart e
  have cap : ∑ e ∈ E, w e ≤ M := by
    refine le_trans ?_ room
    dsimp [w]
    exact_mod_cast SteinerReserveGraph.total_le U W E
  have project :
      eventMass E p (fun A => 2*p*M ≤ (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ)) ≤
        eventMass E p (fun A => 2*p*M ≤ ∑ e ∈ A, w e) := by
    apply event_mono E p0 p1
    intro A _ hA
    apply hA.trans
    dsimp [w]
    exact_mod_cast SteinerReserveGraph.realized_le U W A
  rw [event_upperMass] at project
  exact project.trans (SteinerReserveTail.upper_from_mean_bound E w p0 p1 M0 perEdge cap)

def Bad [Fintype V] (p ell : ℝ) (U W : Finset V) (A : Finset (Sym2 V)) : Prop :=
  ell*(Fintype.card V : ℝ)*p^2*(U.card : ℝ) ≤
    (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ)

/-- The sparse arm parameters for a fixed cut. -/
theorem arm_cut_tail [Fintype V] (E : Finset (Sym2 V)) (U W : Finset V)
    (apart : Disjoint U W) {p ell : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (ell0 : 0 ≤ ell)
    (small : (W.card : ℝ) ≤ ell*(Fintype.card V : ℝ)*p/2) :
    eventMass E p (Bad p ell U W) ≤
      Real.exp (-(ell*(Fintype.card V : ℝ)*p^2*(U.card : ℝ))/12) := by
  let M := ell*(Fintype.card V : ℝ)*p*(U.card : ℝ)/2
  have product := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) U.card)
  have room : (U.card : ℝ)*W.card ≤ M := by dsimp [M]; linarith only [product]
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have event_eq : Bad p ell U W = fun (A : Finset (Sym2 V)) =>
      2*p*M ≤ (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ) := by
    funext A
    unfold Bad
    apply congrArg (fun t : ℝ => t ≤ (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ))
    dsimp [M]
    ring
  rw [event_eq]
  refine (cut_tail E U W apart p0 p1 M0 room).trans_eq ?_
  apply congrArg Real.exp
  dsimp [M]
  ring

/-- The extra small-side condition makes the union bound affordable. -/
theorem size_exponent (N u w : ℕ) {tau : ℝ} (Ntwo : 2 ≤ N) (u1 : 1 ≤ u)
    (rate : 96*Real.log N ≤ tau)
    (entropy : 48*(w : ℝ)*Real.log N ≤ tau*u) :
    (N : ℝ)^(u+w) * Real.exp (-(tau*(u : ℝ))/12) ≤ 1/(N : ℝ)^5 := by
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have log0 := Real.log_nonneg N1
  have ur : (1 : ℝ) ≤ u := by exact_mod_cast u1
  have scaled := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) u)
  have logmul := mul_le_mul_of_nonneg_right ur log0
  have bound : (((u+w : ℕ) : ℝ)*Real.log N) + (-(tau*(u : ℝ))/12) ≤ -5*Real.log N := by
    rw [Nat.cast_add]
    nlinarith only [scaled, entropy, logmul]
  have power : (N : ℝ)^(u+w) = Real.exp (((u+w : ℕ) : ℝ)*Real.log N) := by
    rw [Real.exp_nat_mul, Real.exp_log Npos]
  calc
    _ = Real.exp ((((u+w : ℕ) : ℝ)*Real.log N) + (-(tau*(u : ℝ))/12)) := by
      rw [power, Real.exp_add]
    _ ≤ Real.exp (-5*Real.log N) := Real.exp_le_exp.mpr bound
    _ = _ := by
      rw [show -5*Real.log N = -((5 : ℕ)*Real.log N) by ring, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log Npos, one_div]

def Good [Fintype V] (p ell : ℝ) (A : Finset (Sym2 V)) : Prop :=
  ∀ U W : Finset V, U.Nonempty → Disjoint U W →
    (W.card : ℝ) ≤ ell*(Fintype.card V : ℝ)*p/2 →
    48*(W.card : ℝ)*Real.log (Fintype.card V) ≤ ell*(Fintype.card V : ℝ)*p^2*(U.card : ℝ) →
    ¬ Bad p ell U W A

set_option maxHeartbeats 850000 in
/-- Uniform failure probability over every qualifying disjoint cut. -/
theorem failure_mass [Fintype V] (E : Finset (Sym2 V)) {p ell : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (ell0 : 0 ≤ ell) (Ntwo : 2 ≤ Fintype.card V)
    (rate : 96*Real.log (Fintype.card V) ≤ ell*(Fintype.card V : ℝ)*p^2) :
    eventMass E p (fun A => ¬ Good p ell A) ≤ 2/(Fintype.card V : ℝ)^3 := by
  let N := Fintype.card V
  let tau := ell*(N : ℝ)*p^2
  let eligible (k : ℕ × ℕ) :=
    (k.2 : ℝ) ≤ ell*(N : ℝ)*p/2 ∧ 48*(k.2 : ℝ)*Real.log N ≤ tau*k.1
  let sizes := (Finset.Icc 1 N ×ˢ Finset.range (N+1)).filter eligible
  let cuts (k : ℕ × ℕ) := (((Finset.univ : Finset V).powersetCard k.1) ×ˢ
    ((Finset.univ : Finset V).powersetCard k.2)).filter fun C => Disjoint C.1 C.2
  let B (C : Finset V × Finset V) := Bad p ell C.1 C.2
  let fails (k : ℕ × ℕ) (A : Finset (Sym2 V)) := ∃ C ∈ cuts k, B C A
  have project : eventMass E p (fun A => ¬ Good p ell A) ≤
      eventMass E p (fun A => ∃ k ∈ sizes, fails k A) := by
    apply event_mono E p0 p1
    intro A _ bad
    by_contra absent
    apply bad
    intro U W nonempty apart cap entropy cut
    have hu : U.card ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr nonempty, Finset.card_le_univ _⟩
    have hw : W.card ∈ Finset.range (N+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
    apply absent
    exact ⟨(U.card,W.card), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hw⟩, cap, entropy⟩,
      (U,W), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩, apart⟩, cut⟩
  let tail (k : ℕ × ℕ) := Real.exp (-(tau*(k.1 : ℝ))/12)
  have fixed (k : ℕ × ℕ) (hk : k ∈ sizes) (C : Finset V × Finset V) (hC : C ∈ cuts k) :
      eventMass E p (B C) ≤ tail k := by
    obtain ⟨_,cap,_⟩ := Finset.mem_filter.mp hk
    obtain ⟨inProduct,apart⟩ := Finset.mem_filter.mp hC
    obtain ⟨hu,hw⟩ := Finset.mem_product.mp inProduct
    have huSize := (Finset.mem_powersetCard.mp hu).2
    have hwSize := (Finset.mem_powersetCard.mp hw).2
    have small : (C.2.card : ℝ) ≤ ell*(Fintype.card V : ℝ)*p/2 := by rw [hwSize]; exact cap
    simpa only [B,tail,tau,N,huSize] using arm_cut_tail E C.1 C.2 apart p0 p1 ell0 small
  have perSize (k : ℕ × ℕ) (hk : k ∈ sizes) :
      eventMass E p (fails k) ≤ 1/(N : ℝ)^5 := by
    obtain ⟨inSize,_,entropy⟩ := Finset.mem_filter.mp hk
    obtain ⟨hu,_⟩ := Finset.mem_product.mp inSize
    have count : (cuts k).card ≤ N^(k.1+k.2) := calc
      _ ≤ (((Finset.univ : Finset V).powersetCard k.1) ×ˢ
          ((Finset.univ : Finset V).powersetCard k.2)).card :=
        Finset.card_le_card (Finset.filter_subset ..)
      _ = (N.choose k.1)*(N.choose k.2) := by
        simp only [N,Finset.card_product,Finset.card_powersetCard,Finset.card_univ]
      _ ≤ N^k.1*N^k.2 := Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
      _ = _ := (pow_add ..).symm
    calc
      _ ≤ ∑ C ∈ cuts k, eventMass E p (B C) := FiniteBernoulli.union_bound E p0 p1 _ _
      _ ≤ ∑ _C ∈ cuts k, tail k := Finset.sum_le_sum (fixed k hk)
      _ = ((cuts k).card : ℝ)*tail k := by simp
      _ ≤ (N : ℝ)^(k.1+k.2)*tail k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_pos _).le
      _ ≤ _ := size_exponent N k.1 k.2 Ntwo (Finset.mem_Icc.mp hu).1 rate entropy
  have countSizes : sizes.card ≤ N*(N+1) := by
    refine (Finset.card_le_card (Finset.filter_subset ..)).trans_eq ?_
    simp [Nat.card_Icc]
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have N0 : (0 : ℝ) < N := zero_lt_one.trans_le N1
  have sizeR : (sizes.card : ℝ) ≤ 2*(N : ℝ)^2 := by
    have cap : (sizes.card : ℝ) ≤ (N : ℝ)*((N : ℝ)+1) := by exact_mod_cast countSizes
    exact cap.trans (by nlinarith only [mul_le_mul_of_nonneg_left N1 N0.le])
  calc
    _ ≤ _ := project
    _ ≤ ∑ k ∈ sizes, eventMass E p (fails k) := FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _k ∈ sizes, 1/(N : ℝ)^5 := Finset.sum_le_sum perSize
    _ = (sizes.card : ℝ)*(1/(N : ℝ)^5) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2*(N : ℝ)^2*(1/(N : ℝ)^5) :=
      mul_le_mul_of_nonneg_right sizeR (by positivity)
    _ = _ := by
      change 2*(N : ℝ)^2*(1/(N : ℝ)^5) = 2/(N : ℝ)^3
      field_simp

/-- A graph subgraph can only reduce the cut count. -/
theorem interedges_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : G ≤ H) (U W : Finset V) :
    (G.interedges U W).card ≤ (H.interedges U W).card := by
  apply Finset.card_le_card
  rintro ⟨x,y⟩ inG
  obtain ⟨xu,yw,edge⟩ := G.mk_mem_interedges_iff.mp inG
  exact H.mk_mem_interedges_iff.mpr ⟨xu,yw,sub edge⟩

theorem good_subset [Fintype V] {A D : Finset (Sym2 V)} {p ell : ℝ} (sub : D ⊆ A)
    (good : Good p ell A) : Good p ell D := by
  intro U W ne apart small entropy bad
  have graphs : fromEdgeSet (D : Set (Sym2 V)) ≤ fromEdgeSet (A : Set (Sym2 V)) :=
    SimpleGraph.fromEdgeSet_mono (fun _ hx => sub hx)
  have cut : (((fromEdgeSet (D : Set (Sym2 V))).interedges U W).card : ℝ) ≤
      (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ) := by
    exact_mod_cast interedges_le graphs U W
  exact good U W ne apart small entropy (bad.trans cut)

open SteinerCycleArms SteinerRegularTrimming in
/-- Uniform small-cut control gives the growth hypothesis for one arm
transition, uniformly for every subgraph of the sampled graph. -/
theorem neighbor_expand [Fintype V] (A : Finset (Sym2 V)) {p ell : ℝ}
    (good : Good p ell A) (Ntwo : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) (sub : G ≤ fromEdgeSet (A : Set (Sym2 V))) (U W : Finset V)
    (nonempty : U.Nonempty) (apart : Disjoint U W)
    (degree : ∀ u ∈ U, ell*(Fintype.card V : ℝ)*p^2 ≤ (links G u W).card) :
    min ((ell*(Fintype.card V : ℝ)*p^2/(48*Real.log (Fintype.card V)))*(U.card : ℝ))
      (ell*(Fintype.card V : ℝ)*p/2) < ((nextEndpoints G U W).card : ℝ) := by
  let X := nextEndpoints G U W
  let N := Fintype.card V
  let tau := ell*(N : ℝ)*p^2
  have logpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have subset : X ⊆ W := nextEndpoints_subset G U W
  have enough (u : V) (hu : u ∈ U) : tau ≤ ((links G u X).card : ℝ) := by
    apply (degree u hu).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨inW,edge⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem_nextEndpoints.mpr ⟨inW,u,hu,edge⟩,edge⟩
  have cut : tau*(U.card : ℝ) ≤ ((G.interedges U X).card : ℝ) := by
    calc
      _ = ∑ _u ∈ U, tau := by simp [mul_comm]
      _ ≤ ∑ u ∈ U, ((links G u X).card : ℝ) := Finset.sum_le_sum enough
      _ = _ := by exact_mod_cast sum_links G U X
  have larger : ((G.interedges U X).card : ℝ) ≤
      (((fromEdgeSet (A : Set (Sym2 V))).interedges U X).card : ℝ) := by
    exact_mod_cast interedges_le sub U X
  by_contra! h
  have size := h.trans (min_le_left _ _)
  have room := h.trans (min_le_right _ _)
  have small : 48*(X.card : ℝ)*Real.log N ≤ tau*(U.card : ℝ) := by
    have hc : 0 < 48*Real.log N := by positivity
    have s : (X.card : ℝ) ≤ tau*(U.card : ℝ)/(48*Real.log N) := by
      rwa [div_mul_eq_mul_div] at size
    have finite := (le_div_iff₀ hc).mp s
    linarith only [finite]
  exact good U X nonempty (apart.mono_right subset) room small (cut.trans larger)

open SteinerCycleArms SteinerRegularTrimming in
/-- Compose the cut estimate with the regular-pair arm lemma. Each
growth pair needs a common lower link margin. The final pair only
needs regularity and its density margin. -/
theorem arm_reaches_most [Fintype V] (A : Finset (Sym2 V)) {p ell eps : ℝ}
    (good : Good p ell A) (Ntwo : 2 ≤ Fintype.card V) (p0 : 0 < p) (ell0 : 0 < ell)
    (G : SimpleGraph V) (sub : G ≤ fromEdgeSet (A : Set (Sym2 V))) (pool : ℕ → Finset V)
    {start : V} (ini : start ∈ pool 0) (m steps : ℕ) (m0 : 0 < m)
    (size : ∀ i ≤ steps+2, (pool i).card = m)
    (eps0 : 0 < eps) (eps1 : eps ≤ 1/2)
    (room : eps*(m : ℝ) ≤ ell*(Fintype.card V : ℝ)*p/2)
    (degree : ∀ i < steps+1, ∀ u ∈ pool i,
      ell*(Fintype.card V : ℝ)*p^2 ≤ (links G u (pool (i+1))).card)
    (regular : ∀ i < steps+2, SparsePairs.Regular G eps p (pool i) (pool (i+1)))
    (dense : ∀ i < steps+2, eps*p < SparsePairs.density G (pool i) (pool (i+1)))
    (budget : let L := ell*(Fintype.card V : ℝ)*p^2
      eps*(m : ℝ) ≤ (L/(48*Real.log (Fintype.card V)))^steps*L) :
    (((pool (steps+2) \ reached G pool start (steps+2)).card:ℝ)) < eps*m := by
  let L := ell*(Fintype.card V : ℝ)*p^2
  let R := L/(48*Real.log (Fintype.card V))
  have order : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0<Fintype.card V by omega)
  have L0 : 0 < L := by dsimp [L]; positivity
  have logpos : 0 < Real.log (Fintype.card V) :=
    Real.log_pos (by exact_mod_cast (show 1<Fintype.card V by omega))
  have R0 : 0 < R := by dsimp [R]; positivity
  have eq : nextEndpoints G ({start} : Finset V) (pool 1) = links G start (pool 1) := by
    ext x
    simp only [mem_nextEndpoints,links,Finset.mem_filter,Finset.mem_singleton,exists_eq_left]
  have first : L ≤ ((nextEndpoints G ({start} : Finset V) (pool 1)).card : ℝ) := by
    rw [eq]
    exact degree 0 (by omega) start ini
  have expand (i : ℕ) (hi : i < steps+1) (U : Finset V) (incl : U ⊆ pool i)
      (ne : U.Nonempty) (_ : (U.card : ℝ) < eps*m) :
      min (R*U.card) (eps*m) ≤ ((nextEndpoints G U (pool (i+1))).card : ℝ) := by
    refine (min_le_min_left _ room).trans ?_
    exact (neighbor_expand A good Ntwo G sub U (pool (i+1)) ne
      ((regular i (by omega)).1.mono_left incl) (fun u hu => degree i hi u (incl hu))).le
  exact SteinerCycleArms.arm_reaches_most G pool ini m steps m0 size eps0 eps1 R0 L0
    first expand regular dense budget

end SteinerArmExpansionEvent
