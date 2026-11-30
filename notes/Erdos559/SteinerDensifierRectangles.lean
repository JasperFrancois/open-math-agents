import notes.Erdos559.SteinerDensifierLower
import notes.Erdos559.SteinerDensifierIncidence

/-!
# Red cuts on disjoint families of densifier pieces

In Lemma 5.22 of Draganić and Petrova, every pair of pieces in a matching
layer inherits the status of its two parent blocks. A selected block pair
makes the rectangle complete; every other pair contributes zero. Summing
over disjoint pieces turns a lower bound for each complete rectangle into
the same lower bound for the whole cut.
-/

open Finset SimpleGraph SteinerBipartiteCells SteinerLayerMultiplicity SteinerLayerCoupling
open scoped Classical BigOperators

namespace SteinerDensifierRectangles

variable {V I J H K : Type*}

theorem cut_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset H) (T : Finset K)
    (X : H → Finset V) (Y : K → Finset V)
    (dx : (S : Set H).PairwiseDisjoint X) (dy : (T : Set K).PairwiseDisjoint Y) :
    (G.interedges (S.biUnion X) (T.biUnion Y)).card =
      ∑ a ∈ S, ∑ b ∈ T, (G.interedges (X a) (Y b)).card := by
  change (Rel.interedges G.Adj (S.biUnion X) (T.biUnion Y)).card = _
  rw [Rel.interedges_biUnion_left, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Rel.interedges_biUnion_right, Finset.card_biUnion]
    · rfl
    · exact fun b hb c hc ne => Rel.interedges_disjoint_right G.Adj (X a) (dy hb hc ne)
  · exact fun a ha b hb ne => Rel.interedges_disjoint_left G.Adj (dx ha hb ne) (T.biUnion Y)

section
variable [Fintype V]

/-- Every pair of vertices in the specified parent blocks has the same layer
adjacency. The test also covers equal parent labels, whose block has no edges. -/
theorem parent_adj (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (i : I) (hi : i∈L)
    {a b : J} (ha : a∈labels i) (hb : b∈labels i) {x y : V}
    (hx : x∈B i a) (hy : y∈B i b) :
    (layerGraph B A i).Adj x y ↔ a ≠ b ∧ (i,{a,b})∈A := by
  have uniq {d e : J} {v : V} (hd : d∈labels i) (he : e∈labels i)
      (vd : v∈B i d) (ve : v∈B i e) : d=e := by
    by_contra ne
    exact Finset.disjoint_left.mp (matching i hi hd he ne) vd ve
  change s(x,y) ∈ (layerGraph B A i).edgeSet ↔ _
  rw [←SimpleGraph.mem_edgeFinset,mem_layer B L labels A sub]
  constructor
  · rintro ⟨⟨j,P⟩,hp,rfl,ep⟩
    obtain ⟨d,hd,e,he,de,rfl,u,hu,v,hv,_,pair⟩ :=
      witnesses (B j) (labels j) ((mem_cells L labels _).mp (sub hp)).2 ep
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain rfl := uniq hd ha hu hx
      obtain rfl := uniq he hb hv hy
      exact ⟨de,hp⟩
    · obtain rfl := uniq hd hb hu hy
      obtain rfl := uniq he ha hv hx
      exact ⟨de.symm,by simpa only [Finset.pair_comm e d] using hp⟩
  · rintro ⟨ne,sel⟩
    refine ⟨(i,{a,b}),sel,rfl,?_⟩
    rw [pool_pair (B i) ne]
    exact (CrossPairCount.mem_across ⊤ (B i a) (B i b) _).mpr
      ⟨x,hx,y,hy,(matching i hi ha hb ne).forall_ne_finset hx hy,rfl⟩

omit [Fintype V] in
/-- Cut-count version of the red half-density argument. Each active rectangle
may have its own colouring but is tested against one common red graph. -/
theorem half_cut (G R : SimpleGraph V) (S : Finset H) (T : Finset K)
    (X : H → Finset V) (Y : K → Finset V)
    (dx : (S : Set H).PairwiseDisjoint X) (dy : (T : Set K).PairwiseDisjoint Y)
    (active : H → K → Prop)
    (uniform : ∀ a∈S, ∀ b∈T, ∀ x∈X a, ∀ y∈Y b, G.Adj x y ↔ active a b)
    (half : ∀ a∈S, ∀ b∈T, active a b →
      (X a).card*(Y b).card ≤ 2*(R.interedges (X a) (Y b)).card) :
    (G.interedges (S.biUnion X) (T.biUnion Y)).card ≤
      2*((G ⊓ R).interedges (S.biUnion X) (T.biUnion Y)).card := by
  rw [cut_sum G S T X Y dx dy, cut_sum (G ⊓ R) S T X Y dx dy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  by_cases on : active a b
  · have eq : (G ⊓ R).interedges (X a) (Y b) = R.interedges (X a) (Y b) := by
      ext ⟨x,y⟩
      simp only [SimpleGraph.mk_mem_interedges_iff,SimpleGraph.inf_adj]
      exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,
        fun h => ⟨h.1,h.2.1,(uniform a ha b hb x h.1 y h.2.1).mpr on,h.2.2⟩⟩
    rw [eq]
    exact (Rel.card_interedges_le_mul G.Adj (X a) (Y b)).trans (half a ha b hb on)
  · have empty : G.interedges (X a) (Y b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ he
      rw [SimpleGraph.mk_mem_interedges_iff] at he
      obtain ⟨hx,hy,edge⟩ := he
      exact on ((uniform a ha b hb x hx y hy).mp edge)
    simp [empty]

/-- For piece families inside the two cells, suppressing the bad-cut event
gives the per-layer bound on actual red edges used after Claim 6. -/
theorem red_layer_cut (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (i : I) (hi : i∈L)
    (R : SimpleGraph V) (U W : Finset V) (S : Finset H) (T : Finset K)
    (X : H → Finset V) (Y : K → Finset V) (u : H → J) (v : K → J)
    (dx : (S : Set H).PairwiseDisjoint X) (dy : (T : Set K).PairwiseDisjoint Y)
    (parentsX : ∀ a∈S, u a∈labels i ∧ X a ⊆ B i (u a))
    (parentsY : ∀ b∈T, v b∈labels i ∧ Y b ⊆ B i (v b))
    (sx : S.biUnion X ⊆ U) (sy : T.biUnion Y ⊆ W)
    (p β : ℝ) (m : ℕ)
    (good : ¬SteinerDensifierLower.Bad B p β m i (S.biUnion X) (T.biUnion Y) A)
    (half : ∀ a∈S, ∀ b∈T, u a ≠ v b → (i,{u a,v b})∈A →
      (X a).card*(Y b).card ≤ 2*(R.interedges (X a) (Y b)).card) :
    β^2*(m:ℝ)^2*p/32 ≤ (((R ⊓ layerGraph B A i).interedges U W).card:ℝ) := by
  let G := layerGraph B A i
  have two := half_cut G R S T X Y dx dy (fun a b => u a ≠ v b ∧ (i,{u a,v b})∈A)
    (fun a ha b hb _ hx _ hy => parent_adj B L labels matching A sub i hi
      (parentsX a ha).1 (parentsY b hb).1 ((parentsX a ha).2 hx) ((parentsY b hb).2 hy))
    (fun a ha b hb on => half a ha b hb on.1 on.2)
  have incl : (G ⊓ R).interedges (S.biUnion X) (T.biUnion Y) ⊆
      (R ⊓ G).interedges U W := by
    rintro ⟨x,y⟩ he
    rw [SimpleGraph.mk_mem_interedges_iff] at he ⊢
    obtain ⟨hx,hy,hg,hr⟩ := he
    exact ⟨sx hx,sy hy,hr,hg⟩
  have bound : (G.interedges (S.biUnion X) (T.biUnion Y)).card ≤ 2*((R ⊓ G).interedges U W).card :=
    two.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card incl))
  have bound' : ((G.interedges (S.biUnion X) (T.biUnion Y)).card:ℝ) ≤
      2*((R ⊓ G).interedges U W).card := by exact_mod_cast bound
  have lower : β^2*(m:ℝ)^2*p/16 ≤ ((G.interedges (S.biUnion X) (T.biUnion Y)).card:ℝ) :=
    le_of_not_gt good
  linarith

end

open SteinerDensifierIncidence

/-- Slicing the frequent members by the containing partition cell yields
exactly the vertices counted in Claim 5. -/
theorem rich_union (S : Finset H) (X : H → Finset V) (U : Finset V) (t : ℝ) :
    (frequent S X U t).biUnion (fun a => U ∩ X a) = richVertices S X U t := by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_inter,richVertices]
  aesop

theorem rich_size {X : H → Finset V} {U : Finset V} {t : ℝ} {S : Finset H} {a : H}
    (ha : a ∈ frequent S X U t) : t ≤ ((U ∩ X a).card:ℝ) :=
  (Finset.mem_filter.mp ha).2

theorem rich_disjoint (S : Finset H) (X : H → Finset V) (U : Finset V) (t : ℝ)
    (dx : (S : Set H).PairwiseDisjoint X) :
    ((frequent S X U t : Finset H) : Set H).PairwiseDisjoint (fun a => U ∩ X a) :=
  fun _ ha _ hb ne =>
    (dx (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ne).mono
      Finset.inter_subset_right Finset.inter_subset_right

end SteinerDensifierRectangles
