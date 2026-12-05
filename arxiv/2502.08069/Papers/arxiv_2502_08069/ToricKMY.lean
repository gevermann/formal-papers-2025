module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2502_08069.GraphStructure
public import Papers.arxiv_2502_08069.KMYHeight
public import Papers.arxiv_2502_08069.PrimitiveWalkClassification

/-!
# Knutson–Miller–Yong Decompositions of Edge Toric Ideals of Graphs

This module formalizes Section 1.2 of
`RevisedManuscript.tex` (`arXiv:2502.08069v2`) inside
`namespace Papers.«arxiv-2502.08069»` under standard Lean axioms:

1. **Degenerate KMY decompositions of edge toric ideals**:
   `kmyCIdeal_edgeToricIdeal_ne_top` shows that `C_{y, I_G} ≠ ⊤` for every edge `y` of `G`,
   whence degeneracy reduces to `√C_{y, I_G} = √N_{y, I_G}`
   (`isDegenerateKMY_edgeToricIdeal_iff_radical_eq`). Over a field and finite vertex set, `y`
   defines a degenerate KMY decomposition of `G.edgeToricIdeal K` if and only if `y` divides no
   monomial of any primitive binomial of `G`
   (`isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveBinomial`), equivalently `y` belongs to no
   primitive even closed walk of `G`
   (`isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveEvenClosedWalk`).
2. **Non-bipartiteness under nondegenerate deletion**:
   `not_isBipartite_deleteEdge_of_isNondegenerateKMY` shows that deleting an edge `y` defining a
   nondegenerate KMY decomposition of `G.edgeToricIdeal K` preserves non-bipartiteness of `G`.
3. **Edge-deletion KMY ideal `N_{e, I_G}`, initial ideals, and erratum repair**:
   `comap_rename_deleteEdgeInclusion_edgeToricIdeal`,
   `kmyNIdeal_edgeToricIdeal_eq_map_deleteEdge`, and
   `height_kmyNIdeal_edgeToricIdeal_eq_deleteEdge` identify `N_{e, I_G}` with the edge toric ideal
   of `G \ e` and show height preservation. For initial ideals under a monomial order `m`,
   `initialIdeal_edgeToricIdeal_deleteEdge_le` gives the unconditional inclusion into the span of
   minimal monomial generators not divisible by `e`,
   `initialIdeal_edgeToricIdeal_deleteEdge_of_isYCompatible` and
   `initialIdeal_edgeToricIdeal_deleteEdge_eq_span_of_isYCompatible` prove exact equality when `m`
   is `e`-compatible, and `lemma_1_12_part2_counterexample_c4` exhibits a counterexample on the
   4-cycle `C₄` for a non-`e`-compatible lexicographic order.

## Main declarations

* `kmyCIdeal_edgeToricIdeal_ne_top`, `isDegenerateKMY_edgeToricIdeal_iff_radical_eq`,
  `isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveBinomial`,
  `isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial`,
  `isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveEvenClosedWalk`.
* `not_isBipartite_deleteEdge_of_isNondegenerateKMY`.
* `deleteEdgeInclusion`, `deleteEdgeEquivSubtypeNe`,
  `comap_rename_deleteEdgeInclusion_edgeToricIdeal`,
  `kmyNIdeal_edgeToricIdeal_eq_map_deleteEdge`,
  `height_kmyNIdeal_edgeToricIdeal_eq_deleteEdge`.
* `initialIdeal_edgeToricIdeal_deleteEdge_le`,
  `initialIdeal_edgeToricIdeal_deleteEdge_eq_span_of_isYCompatible`,
  `initialIdeal_edgeToricIdeal_deleteEdge_of_isYCompatible`,
  `lemma_1_12_part2_counterexample_c4`.

## Source correspondence

Corresponds to `RevisedManuscript.tex` (`arXiv:2502.08069v2`), Section 1.2:
* Lemma 1.4 (`\label{lemma: trivial GVD iff not pcew}`):
  `isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveBinomial`,
  `isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial`,
  `isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveEvenClosedWalk`.
* Remark following Lemma 1.4:
  `kmyCIdeal_edgeToricIdeal_ne_top`, `isDegenerateKMY_edgeToricIdeal_iff_radical_eq`.
* Proposition 1.6 (`\label{prop:notBipartiteGVD}`):
  `not_isBipartite_deleteEdge_of_isNondegenerateKMY`.
* Lemma 1.7 (`\label{lemma:N ideal deletion ideal}`):
  `comap_rename_deleteEdgeInclusion_edgeToricIdeal`,
  `kmyNIdeal_edgeToricIdeal_eq_map_deleteEdge`,
  `height_kmyNIdeal_edgeToricIdeal_eq_deleteEdge`,
  `initialIdeal_edgeToricIdeal_deleteEdge_le`,
  `initialIdeal_edgeToricIdeal_deleteEdge_eq_span_of_isYCompatible`,
  `initialIdeal_edgeToricIdeal_deleteEdge_of_isYCompatible`,
  `lemma_1_12_part2_counterexample_c4`.
  Note: the second claim of Lemma 1.7 omits the assumption that the monomial order `<` is
  `e`-compatible; without `e`-compatibility, equality fails on `C₄` with lexicographic order
  `e₁ > e₂ > e₃ > e₄` and `e = e₂` (`lemma_1_12_part2_counterexample_c4`), while exact equality
  holds under `IsYCompatible m e` and the `≤` inclusion holds unconditionally.
-/

public section

namespace Papers.arxiv_2502_08069

open Finset Ideal MvPolynomial SimpleGraph
open scoped MonomialOrder

/-! ### 1. Degenerate KMY Decompositions of Edge Toric Ideals -/

section DegenerateToricKMY

private lemma exists_mem_notMem_of_edge_ne {V : Type*} {G : SimpleGraph V} {e y : G.edgeSet}
    (hne : e ≠ y) : ∃ w : V, w ∈ e.1 ∧ w ∉ y.1 := by
  rcases e with ⟨es, hes⟩
  rcases y with ⟨ys, hys⟩
  have hne' : es ≠ ys := fun h ↦ hne (Subtype.ext h)
  induction es using Sym2.ind with
  | _ a b =>
    induction ys using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp hes)
      by_cases ha : a ∈ s(c, d)
      · by_cases hb : b ∈ s(c, d)
        · exfalso; apply hne'
          simp only [Sym2.mem_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
        · exact ⟨b, by simp, hb⟩
      · exact ⟨a, by simp, ha⟩

private lemma linearCombination_edgeExponent_eq_smul_iff {V : Type*} {G : SimpleGraph V}
    {y : G.edgeSet} {β : G.edgeSet →₀ ℕ} {k : ℕ} :
    Finsupp.linearCombination ℕ G.edgeExponent β = k • G.edgeExponent y ↔
      β = Finsupp.single y k := by
  classical
  constructor
  · intro h
    have hzero : ∀ e : G.edgeSet, e ≠ y → β e = 0 := by
      intro e hne
      obtain ⟨w, hwe, hwy⟩ := exists_mem_notMem_of_edge_ne hne
      have hw_rhs : (k • G.edgeExponent y) w = 0 := by
        rw [Finsupp.smul_apply, smul_eq_mul, SimpleGraph.edgeExponent_apply]
        have hy0 : edgeSym2Exponent y.1 w = 0 :=
          Nat.eq_zero_of_not_pos (mt SimpleGraph.edgeSym2Exponent_pos_iff.mp hwy)
        rw [hy0, mul_zero]
      have hw_lhs := congrArg (fun f : V →₀ ℕ ↦ f w) h
      rw [hw_rhs, Finsupp.linearCombination_apply, Finsupp.sum_apply] at hw_lhs
      by_contra hbe
      have hpos : 0 < β e * G.edgeExponent e w := by
        have he_pos : 0 < G.edgeExponent e w := by
          rw [SimpleGraph.edgeExponent_apply]
          exact SimpleGraph.edgeSym2Exponent_pos_iff.mpr hwe
        exact Nat.mul_pos (Nat.pos_of_ne_zero hbe) he_pos
      have hle : β e * G.edgeExponent e w ≤
          β.sum (fun e' c ↦ (c • G.edgeExponent e') w) :=
        Finset.single_le_sum (f := fun e' ↦ (β e' • G.edgeExponent e') w)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hbe)
      omega
    have hβ_eq : β = Finsupp.single y (β y) := by
      ext e
      by_cases hey : e = y
      · subst hey; simp
      · simp [hey, hzero e hey]
    rw [hβ_eq, Finsupp.linearCombination_single] at h
    rcases y with ⟨ys, hys⟩
    induction ys using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp hys)
      have ha := congrArg (fun f : V →₀ ℕ ↦ f a) h
      simp only [Finsupp.smul_apply, smul_eq_mul, SimpleGraph.edgeExponent_mk,
        Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab,
        add_zero, mul_one] at ha
      rw [hβ_eq, ha]
  · rintro rfl
    rw [Finsupp.linearCombination_single]

private lemma coeff_single_eq_zero_of_mem_edgeToricIdeal {V K : Type*} [CommRing K]
    {G : SimpleGraph V} {y : G.edgeSet} {f : MvPolynomial G.edgeSet K}
    (hf : f ∈ G.edgeToricIdeal K) (k : ℕ) :
    f.coeff (Finsupp.single y k) = 0 := by
  classical
  have h0 : G.edgeToricHom K f = 0 := (SimpleGraph.mem_edgeToricIdeal_iff).mp hf
  have hc := congrArg (fun p : MvPolynomial V K ↦ p.coeff (k • G.edgeExponent y)) h0
  rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at hc
  simp only [SimpleGraph.edgeToricHom_monomial, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  by_cases hmem : Finsupp.single y k ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.single y k)] at hc
    · rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Finsupp.linearCombination_single _ _ _) h] at hc
    · intro β _ hne
      exact ite_eq_right_iff.mpr fun heq ↦
        absurd (linearCombination_edgeExponent_eq_smul_iff.mp heq) hne
    · intro hnot; exact absurd hmem hnot
  · exact MvPolynomial.notMem_support_iff.mp hmem

/-- For any edge `y` of a simple graph `G` over a nontrivial commutative ring `K`, the KMY ideal
`C_{y, I_G}` is a proper ideal (`C_{y, I_G} ≠ ⊤`). -/
theorem kmyCIdeal_edgeToricIdeal_ne_top {V K : Type*} [CommRing K] [Nontrivial K]
    (G : SimpleGraph V) (y : G.edgeSet) :
    kmyCIdeal y (G.edgeToricIdeal K) ≠ ⊤ := by
  have hle : kmyCIdeal y (G.edgeToricIdeal K) ≤
      RingHom.ker (MvPolynomial.constantCoeff (σ := G.edgeSet) (R := K)) := by
    rw [kmyCIdeal_def, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.constantCoeff_eq,
      coeff_yLeadingCoeff_of_eq_zero (by simp : (0 : G.edgeSet →₀ ℕ) y = 0), zero_add]
    exact coeff_single_eq_zero_of_mem_edgeToricIdeal hf (yDegree y f)
  intro htop
  have h1 : (1 : MvPolynomial G.edgeSet K) ∈
      RingHom.ker (MvPolynomial.constantCoeff (σ := G.edgeSet) (R := K)) :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- For the edge toric ideal `G.edgeToricIdeal K` over a nontrivial commutative ring `K`, a KMY
decomposition at `y` is degenerate if and only if `√C_{y, I_G} = √N_{y, I_G}`. -/
theorem isDegenerateKMY_edgeToricIdeal_iff_radical_eq {V K : Type*} [CommRing K] [Nontrivial K]
    (G : SimpleGraph V) (y : G.edgeSet) :
    IsDegenerateKMY y (G.edgeToricIdeal K) ↔
      (kmyCIdeal y (G.edgeToricIdeal K)).radical = (kmyNIdeal y (G.edgeToricIdeal K)).radical := by
  simp [isDegenerateKMY_iff, kmyCIdeal_edgeToricIdeal_ne_top G y]

private lemma yDegree_monomial_sub_monomial_of_pos_zero {σ K : Type*} [CommRing K] [Nontrivial K]
    {y : σ} {u v : σ →₀ ℕ} (hu : 0 < u y) (hv : v y = 0) :
    yDegree y (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1) = u y ∧
      yInitForm y (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1) =
        MvPolynomial.monomial u 1 := by
  classical
  have huv : u ≠ v := fun h ↦ by rw [h, hv] at hu; exact Nat.lt_irrefl 0 hu
  let f : MvPolynomial σ K := MvPolynomial.monomial u 1 - MvPolynomial.monomial v 1
  have hu_supp : u ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm huv), sub_zero]
    exact one_ne_zero
  have hdeg : yDegree y f = u y := by
    refine le_antisymm ?_ (le_yDegree hu_supp)
    rw [yDegree_def, MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun d hd ↦ ?_
    rw [weight_yWeight]
    have hd' := MvPolynomial.support_sub σ _ _ hd
    rcases Finset.mem_union.mp hd' with hdu | hdv
    · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdu)]
    · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdv), hv]
      exact Nat.zero_le _
  refine ⟨hdeg, ?_⟩
  ext d
  rw [coeff_yInitForm, hdeg, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  by_cases hdu : u = d
  · subst hdu
    simp [huv.symm]
  · by_cases hdv : v = d
    · subst hdv
      have hne : v y ≠ u y := by omega
      simp [hne, hdu]
    · simp [hdu, hdv]

private lemma yDegree_monomial_sub_monomial_eq_zero {σ K : Type*} [CommRing K]
    {y : σ} {u v : σ →₀ ℕ} (hu : u y = 0) (hv : v y = 0) :
    yDegree y (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1) = 0 := by
  classical
  rw [yDegree_eq_zero_iff]
  intro d hd
  have hd' := MvPolynomial.support_sub σ _ _ hd
  rcases Finset.mem_union.mp hd' with hdu | hdv
  · rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdu)]
  · rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdv)]

/-- **Characterization of degenerate KMY decompositions of edge toric ideals.**
Over a field `K` and finite vertex type `V`, an edge `y` of `G` defines a degenerate KMY
decomposition of `G.edgeToricIdeal K` if and only if `y` does not divide either monomial of any
primitive binomial of `G`. -/
theorem isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveBinomial {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (y : G.edgeSet) :
    IsDegenerateKMY y (G.edgeToricIdeal K) ↔
      ∀ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v → u y = 0 ∧ v y = 0 := by
  classical
  obtain ⟨m₀⟩ := (inferInstance : Nonempty (MonomialOrder G.edgeSet))
  let m : MonomialOrder G.edgeSet := m₀.weightRefinement (yWeight y)
  have hm : IsYCompatible m y := isYCompatible_weightRefinement m₀ y
  constructor
  · intro hdeg u v hprim
    have hrad := (isDegenerateKMY_edgeToricIdeal_iff_radical_eq G y).mp hdeg
    have hinit : G.edgeToricIdeal K = yInitIdeal y (G.edgeToricIdeal K) :=
      (eq_of_radical_kmyCIdeal_eq_radical_kmyNIdeal y (G.edgeToricIdeal K)
        (edgeToricIdeal_isRadical K G) m hm hrad).2.1
    have hzero : ∀ a b : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G a b → a y = 0 := by
      intro a b hab
      by_contra ha
      have ha_pos : 0 < a y := Nat.pos_of_ne_zero ha
      have hb0 : b y = 0 := hab.eq_zero_of_pos ha_pos
      have hmem : MvPolynomial.monomial a (1 : K) ∈ G.edgeToricIdeal K := by
        rw [hinit, ← (yDegree_monomial_sub_monomial_of_pos_zero (K := K) ha_pos hb0).2]
        exact yInitForm_mem_yInitIdeal (hab.mem_edgeToricIdeal K)
      exact monomial_notMem_edgeToricIdeal one_ne_zero hmem
    exact ⟨hzero u v hprim, hzero v u hprim.symm⟩
  · intro hzero
    have hgb : m.IsGroebnerBasis (primitiveBinomialSet K G) (G.edgeToricIdeal K) :=
      (isUniversalGroebnerBasis_primitiveBinomialSet K G).isGroebnerBasis m
    have hy0 : ∀ g ∈ primitiveBinomialSet K G, yDegree y g = 0 := by
      intro g hg
      rw [primitiveBinomialSet_def] at hg
      rcases hg with ⟨u, v, hprim, rfl⟩
      obtain ⟨hu, hv⟩ := hzero u v hprim
      exact yDegree_monomial_sub_monomial_eq_zero hu hv
    have hC_img : yLeadingCoeff y '' primitiveBinomialSet K G = primitiveBinomialSet K G := by
      ext g
      exact ⟨by rintro ⟨p, hp, rfl⟩; rwa [yLeadingCoeff_eq_self_of_yDegree_eq_zero (hy0 p hp)],
        fun hg ↦ ⟨g, hg, yLeadingCoeff_eq_self_of_yDegree_eq_zero (hy0 g hg)⟩⟩
    have hN_set : {g ∈ primitiveBinomialSet K G | yDegree y g = 0} = primitiveBinomialSet K G := by
      ext g; exact ⟨fun hg ↦ hg.1, fun hg ↦ ⟨hg, hy0 g hg⟩⟩
    have hCN : kmyCIdeal y (G.edgeToricIdeal K) = kmyNIdeal y (G.edgeToricIdeal K) := by
      rw [hm.kmyCIdeal_eq_span hgb, hm.kmyNIdeal_eq_span hgb, hC_img, hN_set]
    exact (isDegenerateKMY_edgeToricIdeal_iff_radical_eq G y).mpr (by rw [hCN])

/-- An edge `y` of a finite simple graph `G` defines a nondegenerate KMY decomposition of
`G.edgeToricIdeal K` over a field `K` if and only if `y` divides some monomial of some primitive
binomial of `G`. -/
theorem isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (y : G.edgeSet) :
    IsNondegenerateKMY y (G.edgeToricIdeal K) ↔
      ∃ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v ∧ (0 < u y ∨ 0 < v y) := by
  rw [isNondegenerateKMY_def, isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveBinomial]
  push Not
  constructor
  · rintro ⟨u, v, hprim, hne⟩
    refine ⟨u, v, hprim, ?_⟩
    by_cases hu : u y = 0
    · exact Or.inr (Nat.pos_of_ne_zero (hne hu))
    · exact Or.inl (Nat.pos_of_ne_zero hu)
  · rintro ⟨u, v, hprim, hpos⟩
    refine ⟨u, v, hprim, fun hu ↦ ?_⟩
    rcases hpos with h | h
    · omega
    · exact Nat.ne_of_gt h

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finsupp.add_apply, ih, Finset.sum_insert hj]

/-- An edge `y` of a finite simple graph `G` defines a degenerate KMY decomposition of
`G.edgeToricIdeal K` over a field `K` if and only if `y` does not lie in the edge set of any
even closed walk realizing a primitive binomial of `G`. -/
theorem isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveEvenClosedWalk {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (y : G.edgeSet) :
    IsDegenerateKMY y (G.edgeToricIdeal K) ↔
      ∀ (t : ℕ) (W : G.EvenClosedWalk t),
        (∃ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v ∧
          u = ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1 ∧
          v = ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) →
        y.1 ∉ W.edgeSet := by
  classical
  rw [isDegenerateKMY_edgeToricIdeal_iff_not_mem_primitiveBinomial]
  constructor
  · rintro hzero t W ⟨u, v, hprim, hu, hv⟩ hyW
    obtain ⟨hu0, hv0⟩ := hzero u v hprim
    rcases hyW with ⟨i, hi⟩ | ⟨i, hi⟩
    · have heq : W.oddEdgeElem i = y := Subtype.ext hi
      have hpos : 0 < u y := by
        rw [hu, finsupp_finset_sum_apply]
        exact lt_of_lt_of_le (by simp [heq] : 0 < Finsupp.single (W.oddEdgeElem i) 1 y)
          (Finset.single_le_sum (f := fun j : Fin t ↦ Finsupp.single (W.oddEdgeElem j) 1 y)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      omega
    · have heq : W.evenEdgeElem i = y := Subtype.ext hi
      have hpos : 0 < v y := by
        rw [hv, finsupp_finset_sum_apply]
        exact lt_of_lt_of_le (by simp [heq] : 0 < Finsupp.single (W.evenEdgeElem i) 1 y)
          (Finset.single_le_sum (f := fun j : Fin t ↦ Finsupp.single (W.evenEdgeElem j) 1 y)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      omega
  · intro hwalk u v hprim
    obtain ⟨t, W, _, _, hu, hv⟩ := hprim.exists_evenClosedWalk
    have hnot : y.1 ∉ W.edgeSet := hwalk t W ⟨u, v, hprim, hu, hv⟩
    constructor
    · rw [hu, finsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : W.oddEdgeElem i ≠ y := fun heq ↦
        hnot (by rw [← congrArg Subtype.val heq]; exact W.oddEdge_mem_edgeSet i)
      exact Finsupp.single_eq_of_ne hne.symm
    · rw [hv, finsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : W.evenEdgeElem i ≠ y := fun heq ↦
        hnot (by rw [← congrArg Subtype.val heq]; exact Or.inr ⟨i, rfl⟩)
      exact Finsupp.single_eq_of_ne hne.symm

end DegenerateToricKMY

/-! ### 2. Non-Bipartiteness Under Nondegenerate Edge Deletion -/

section NonbipartiteDeletion

/-- If `G` is a non-bipartite finite simple graph and `y` defines a nondegenerate KMY decomposition
of `G.edgeToricIdeal K` over a field `K`, then `G.deleteEdges {y.1}` is still not bipartite. -/
theorem not_isBipartite_deleteEdge_of_isNondegenerateKMY {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) (y : G.edgeSet)
    (hnd : IsNondegenerateKMY y (G.edgeToricIdeal K)) :
    ¬ (G.deleteEdges {y.1}).IsBipartite := by
  intro hbip
  obtain ⟨u, v, hprim, hy_pos⟩ :=
    (isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial G y).mp hnd
  let H := primitiveSubgraph G u v
  have hle : H ≤ G := primitiveSubgraph_le G u v
  have hyH : y.1 ∈ H.edgeSet := (mem_edgeSet_primitiveSubgraph_iff G u v).mpr hy_pos
  rcases hprim.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles with
    ⟨t, W, hcyc, hWedge⟩ | ⟨w₁, w₂, c₁, c₂, hc₁, hodd₁, hc₂, hodd₂, hdisj⟩
  · have ht1 : 1 ≤ t := by have := hcyc.1; omega
    let cG := (W.toWalk ht1).mapLe hle
    have hcG : cG.IsCycle := ((W.isCycle_iff_toWalk_isCycle ht1).mp hcyc).mapLe hle
    have heven : Even cG.length := by
      rw [Walk.length_mapLe, W.length_toWalk ht1]
      exact ⟨t, by ring⟩
    have hy_mem : y.1 ∈ cG.edges := by
      rw [Walk.edges_mapLe_eq_edges]
      exact Walk.mem_edgeSet.mp (by rw [W.edgeSet_toWalk ht1, hWedge]; exact hyH)
    exact notMem_edges_of_isCycle_even_of_deleteEdges_isBipartite hnb hbip hcG heven hy_mem
  · have h1 : y.1 ∈ (c₁.mapLe hle).edges :=
      mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite hbip (hc₁.mapLe hle)
        (by rwa [Walk.length_mapLe])
    have h2 : y.1 ∈ (c₂.mapLe hle).edges :=
      mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite hbip (hc₂.mapLe hle)
        (by rwa [Walk.length_mapLe])
    rw [Walk.edges_mapLe_eq_edges] at h1 h2
    exact hdisj y.1 h1 h2

end NonbipartiteDeletion

/-! ### 3. Edge-Deletion KMY Ideal `N_{e, I_G}`, Initial Ideals, and `C₄` Counterexample -/

section DeletionIdeal

/-- Inclusion of edges of `G.deleteEdges {e.1}` into edges of `G`. -/
def deleteEdgeInclusion {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (G.deleteEdges {e.1}).edgeSet → G.edgeSet :=
  fun x ↦ ⟨x.1, SimpleGraph.edgeSet_mono (G.deleteEdges_le {e.1}) x.2⟩

/-- Definitional unfolding of `deleteEdgeInclusion`. -/
theorem deleteEdgeInclusion_def {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    deleteEdgeInclusion G e =
      fun x ↦ ⟨x.1, SimpleGraph.edgeSet_mono (G.deleteEdges_le {e.1}) x.2⟩ := by
  rfl

@[simp]
theorem coe_deleteEdgeInclusion {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (x : (G.deleteEdges {e.1}).edgeSet) :
    (deleteEdgeInclusion G e x : Sym2 V) = x.1 := by
  rfl

theorem deleteEdgeInclusion_injective {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    Function.Injective (deleteEdgeInclusion G e) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : G.edgeSet ↦ z.1) h)

theorem deleteEdgeInclusion_ne {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (x : (G.deleteEdges {e.1}).edgeSet) :
    deleteEdgeInclusion G e x ≠ e := by
  rcases x with ⟨xs, hxs⟩
  intro heq
  rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hxs
  exact hxs.2 (congrArg (fun z : G.edgeSet ↦ z.1) heq)

/-- Equivalence between edges of `G.deleteEdges {e.1}` and edges of `G` distinct from `e`. -/
def deleteEdgeEquivSubtypeNe {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (G.deleteEdges {e.1}).edgeSet ≃ {x : G.edgeSet // x ≠ e} where
  toFun x := ⟨deleteEdgeInclusion G e x, deleteEdgeInclusion_ne G e x⟩
  invFun x := ⟨x.1.1, by
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

@[simp]
theorem deleteEdgeEquivSubtypeNe_apply {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (x : (G.deleteEdges {e.1}).edgeSet) :
    (deleteEdgeEquivSubtypeNe G e x : G.edgeSet) = deleteEdgeInclusion G e x := by
  rfl

@[simp]
theorem deleteEdgeEquivSubtypeNe_symm_apply {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (x : {x : G.edgeSet // x ≠ e}) :
    ((deleteEdgeEquivSubtypeNe G e).symm x : Sym2 V) = x.1.1 := by
  rfl

private lemma exists_rename_deleteEdgeInclusion_eq_of_yDegree_eq_zero {V R : Type*}
    [CommSemiring R] {G : SimpleGraph V} {e : G.edgeSet} {f : MvPolynomial G.edgeSet R}
    (hf : yDegree e f = 0) :
    ∃ g : MvPolynomial (G.deleteEdges {e.1}).edgeSet R,
      MvPolynomial.rename (deleteEdgeInclusion G e) g = f := by
  obtain ⟨g₀, hg₀⟩ := exists_rename_eq_of_yDegree_eq_zero hf
  refine ⟨MvPolynomial.rename (deleteEdgeEquivSubtypeNe G e).symm g₀, ?_⟩
  rw [MvPolynomial.rename_rename]
  have hcomp : deleteEdgeInclusion G e ∘ (deleteEdgeEquivSubtypeNe G e).symm = Subtype.val := by
    ext x; rfl
  rw [hcomp, hg₀]

private lemma yDegree_rename_deleteEdgeInclusion {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {e : G.edgeSet} (g : MvPolynomial (G.deleteEdges {e.1}).edgeSet R) :
    yDegree e (MvPolynomial.rename (deleteEdgeInclusion G e) g) = 0 := by
  classical
  rw [yDegree_eq_zero_iff]
  intro d hd
  rw [MvPolynomial.support_rename_of_injective (deleteEdgeInclusion_injective G e),
    Finset.mem_image] at hd
  obtain ⟨a, _, rfl⟩ := hd
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨x, hx⟩
  exact deleteEdgeInclusion_ne G e x hx

/-- Contraction of `G.edgeToricIdeal K` along `MvPolynomial.rename (deleteEdgeInclusion G e)`
equals `(G.deleteEdges {e.1}).edgeToricIdeal K`. -/
theorem comap_rename_deleteEdgeInclusion_edgeToricIdeal {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (e : G.edgeSet) :
    (G.edgeToricIdeal K).comap (MvPolynomial.rename (deleteEdgeInclusion G e)).toRingHom =
      (G.deleteEdges {e.1}).edgeToricIdeal K := by
  have hhom : (G.edgeToricHom K).comp (MvPolynomial.rename (deleteEdgeInclusion G e)) =
      (G.deleteEdges {e.1}).edgeToricHom K := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    simp [SimpleGraph.edgeToricHom_X]
  ext p
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    SimpleGraph.mem_edgeToricIdeal_iff]
  have hp := AlgHom.congr_fun hhom p
  simp only [AlgHom.comp_apply] at hp
  rw [hp]

/-- **KMY deletion ideal equals the edge-deletion toric ideal.**
For any simple graph `G`, edge `e`, and commutative ring `K`, `N_{e, I_G}` equals the extension of
`(G.deleteEdges {e.1}).edgeToricIdeal K` along `deleteEdgeInclusion G e`. -/
theorem kmyNIdeal_edgeToricIdeal_eq_map_deleteEdge {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (e : G.edgeSet) :
    kmyNIdeal e (G.edgeToricIdeal K) =
      ((G.deleteEdges {e.1}).edgeToricIdeal K).map
        (MvPolynomial.rename (deleteEdgeInclusion G e)).toRingHom := by
  let ι := deleteEdgeInclusion G e
  refine le_antisymm ?_ ?_
  · rw [kmyNIdeal_def, Ideal.span_le]
    rintro f ⟨hfI, hfy⟩
    obtain ⟨g, rfl⟩ := exists_rename_deleteEdgeInclusion_eq_of_yDegree_eq_zero hfy
    have hg : g ∈ (G.deleteEdges {e.1}).edgeToricIdeal K := by
      rw [← comap_rename_deleteEdgeInclusion_edgeToricIdeal G e]
      exact hfI
    exact Ideal.mem_map_of_mem _ hg
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap]
    have hgI : MvPolynomial.rename ι g ∈ G.edgeToricIdeal K := by
      rw [← comap_rename_deleteEdgeInclusion_edgeToricIdeal G e] at hg
      exact hg
    exact mem_kmyNIdeal_of_yDegree_eq_zero hgI (yDegree_rename_deleteEdgeInclusion g)

/-- Over a field `K` and finite vertex type `V`, the height of `kmyNIdeal e (G.edgeToricIdeal K)`
equals the height of `(G.deleteEdges {e.1}).edgeToricIdeal K`. -/
theorem height_kmyNIdeal_edgeToricIdeal_eq_deleteEdge {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    (kmyNIdeal e (G.edgeToricIdeal K)).height =
      ((G.deleteEdges {e.1}).edgeToricIdeal K).height := by
  rw [kmyNIdeal_edgeToricIdeal_eq_map_deleteEdge]
  let J := (G.deleteEdges {e.1}).edgeToricIdeal K
  let ψ := MvPolynomial.renameEquiv K (deleteEdgeEquivSubtypeNe G e)
  have hcomp : (MvPolynomial.rename (deleteEdgeInclusion G e)).toRingHom =
      (MvPolynomial.rename (Subtype.val : {x : G.edgeSet // x ≠ e} → G.edgeSet)).toRingHom.comp
        ψ.toRingHom := by
    ext x
    · simp [ψ]
    · simp [ψ]
  rw [hcomp, ← Ideal.map_map, height_map_rename_subtype_ne e]
  have hJ_ne : J ≠ ⊤ := (edgeToricIdeal_isPrime K (G.deleteEdges {e.1})).ne_top
  have hJ'_ne : J.map ψ.toRingHom ≠ ⊤ := by
    have : J.IsPrime := edgeToricIdeal_isPrime K (G.deleteEdges {e.1})
    exact (Ideal.map_isPrime_of_equiv ψ.toRingEquiv).ne_top
  have hdim : ringKrullDim (MvPolynomial {x : G.edgeSet // x ≠ e} K ⧸ J.map ψ.toRingHom) =
      ringKrullDim (MvPolynomial (G.deleteEdges {e.1}).edgeSet K ⧸ J) :=
    ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv J (J.map ψ.toRingHom) ψ.toRingEquiv rfl).symm
  have hcard : Nat.card {x : G.edgeSet // x ≠ e} = Nat.card (G.deleteEdges {e.1}).edgeSet :=
    Nat.card_congr (deleteEdgeEquivSubtypeNe G e).symm
  have h1 := height_add_ringKrullDim_quotient_mvPolynomial hJ'_ne
  have h2 := height_add_ringKrullDim_quotient_mvPolynomial hJ_ne
  rw [hdim, hcard] at h1
  have hd_bot : ringKrullDim (MvPolynomial (G.deleteEdges {e.1}).edgeSet K ⧸ J) ≠ ⊥ := by
    intro hbot
    rw [hbot, WithBot.add_bot] at h2
    exact WithBot.bot_ne_coe h2
  lift ringKrullDim (MvPolynomial (G.deleteEdges {e.1}).edgeSet K ⧸ J) to ℕ∞ using hd_bot with d
  have h1' : (J.map ψ.toRingHom).height + d = Nat.card (G.deleteEdges {e.1}).edgeSet :=
    WithBot.coe_injective (by simpa only [WithBot.coe_add, WithBot.coe_natCast] using h1)
  have h2' : J.height + d = Nat.card (G.deleteEdges {e.1}).edgeSet :=
    WithBot.coe_injective (by simpa only [WithBot.coe_add, WithBot.coe_natCast] using h2)
  have hd_top : d ≠ ⊤ := fun htop ↦ by
    rw [htop, add_top] at h2'
    exact absurd h2' (ENat.top_ne_natCast _)
  exact WithTop.add_right_cancel hd_top (h1'.trans h2'.symm)

/-- **Sharp repair (unconditional inclusion) for initial ideals under edge deletion.**
For every monomial order `m` on `G.edgeSet` and every edge `e`, the extended initial ideal of
`I_{G \ e}` under the restricted monomial order `m'` is contained in the ideal generated by the
minimal monomial generators of `in_m(I_G)` not divisible by `e`. -/
theorem initialIdeal_edgeToricIdeal_deleteEdge_le {V K : Type*} [Field K]
    (G : SimpleGraph V) (e : G.edgeSet) (m : MonomialOrder G.edgeSet) :
    let ι := deleteEdgeInclusion G e
    let m' := restrictMonomialOrder m ι (deleteEdgeInclusion_injective G e)
    (m'.initialIdeal ((G.deleteEdges {e.1}).edgeToricIdeal K)).map
        (MvPolynomial.rename ι).toRingHom ≤
      Ideal.span ((fun β ↦ MvPolynomial.monomial β (1 : K)) ''
        {β ∈ MvPolynomial.minimalMonomialExponents (m.initialIdeal (G.edgeToricIdeal K)) |
          β e = 0}) := by
  classical
  dsimp only
  let ι := deleteEdgeInclusion G e
  let m' := restrictMonomialOrder m ι (deleteEdgeInclusion_injective G e)
  have hm_compat : ∀ a b : (G.deleteEdges {e.1}).edgeSet →₀ ℕ,
      a ≼[m'] b ↔ a.mapDomain ι ≼[m] b.mapDomain ι :=
    restrictMonomialOrder_le_iff m (deleteEdgeInclusion_injective G e)
  rw [m'.initialIdeal_eq_span_monomial, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨_, ⟨f, ⟨hfI, hf0⟩, rfl⟩, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_monomial]
  have hf_mem : MvPolynomial.rename ι f ∈ G.edgeToricIdeal K := by
    rw [← comap_rename_deleteEdgeInclusion_edgeToricIdeal G e] at hfI
    exact hfI
  have hf_ne0 : MvPolynomial.rename ι f ≠ 0 :=
    fun h ↦ hf0 (MvPolynomial.rename_injective ι (deleteEdgeInclusion_injective G e)
      (by simpa using h))
  have hdeg : m.degree (MvPolynomial.rename ι f) = (m'.degree f).mapDomain ι :=
    m.degree_rename hm_compat f
  have hγ_mem : (m'.degree f).mapDomain ι ∈
      MvPolynomial.monomialUpperSet (m.initialIdeal (G.edgeToricIdeal K)) := by
    rw [MvPolynomial.mem_monomialUpperSet_iff, ← hdeg]
    exact m.monomial_degree_mem_initialIdeal hf_mem hf_ne0
  obtain ⟨β, hβ_min, hβ_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγ_mem
  have hγe : ((m'.degree f).mapDomain ι) e = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨x, hx⟩; exact deleteEdgeInclusion_ne G e x hx
  have hβe : β e = 0 := Nat.eq_zero_of_le_zero (hγe ▸ hβ_le e)
  exact MvPolynomial.monomial_one_mem_of_le hβ_le (Ideal.subset_span ⟨β, ⟨hβ_min, hβe⟩, rfl⟩)

private lemma mapDomain_comapDomain_deleteEdgeInclusion {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) {β : G.edgeSet →₀ ℕ} (hβe : β e = 0) :
    (β.comapDomain (deleteEdgeInclusion G e)
      (deleteEdgeInclusion_injective G e).injOn).mapDomain (deleteEdgeInclusion G e) = β := by
  let ι := deleteEdgeInclusion G e
  have hι := deleteEdgeInclusion_injective G e
  ext x
  by_cases hxe : x = e
  · subst x
    rw [hβe, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨y, hy⟩; exact deleteEdgeInclusion_ne G e y hy
  · let y : (G.deleteEdges {e.1}).edgeSet := (deleteEdgeEquivSubtypeNe G e).symm ⟨x, hxe⟩
    have hyx : ι y = x := Subtype.ext rfl
    rw [← hyx, Finsupp.mapDomain_apply_of_injective hι, Finsupp.comapDomain_apply]

/-- **Sharp repair (`e`-compatible equality in `K[E(G \ e)]`).**
When `m` is `e`-compatible (`IsYCompatible m e`), the initial ideal of `I_{G \ e}` under the
restricted order `m'` is generated precisely by the minimal monomial generators of `in_m(I_G)`
whose support avoids `e`. -/
theorem initialIdeal_edgeToricIdeal_deleteEdge_eq_span_of_isYCompatible {V K : Type*} [Field K]
    (G : SimpleGraph V) (e : G.edgeSet) (m : MonomialOrder G.edgeSet) (hm : IsYCompatible m e) :
    let ι := deleteEdgeInclusion G e
    let m' := restrictMonomialOrder m ι (deleteEdgeInclusion_injective G e)
    m'.initialIdeal ((G.deleteEdges {e.1}).edgeToricIdeal K) =
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : K)) ''
        {α : (G.deleteEdges {e.1}).edgeSet →₀ ℕ |
          α.mapDomain ι ∈ MvPolynomial.minimalMonomialExponents
            (m.initialIdeal (G.edgeToricIdeal K))}) := by
  classical
  dsimp only
  let ι := deleteEdgeInclusion G e
  let m' := restrictMonomialOrder m ι (deleteEdgeInclusion_injective G e)
  have hι := deleteEdgeInclusion_injective G e
  have hm_compat : ∀ a b : (G.deleteEdges {e.1}).edgeSet →₀ ℕ,
      a ≼[m'] b ↔ a.mapDomain ι ≼[m] b.mapDomain ι :=
    restrictMonomialOrder_le_iff m hι
  refine le_antisymm ?_ ?_
  · rw [m'.initialIdeal_eq_span_monomial, Ideal.span_le]
    rintro _ ⟨_, ⟨f, ⟨hfI, hf0⟩, rfl⟩, rfl⟩
    have hf_mem : MvPolynomial.rename ι f ∈ G.edgeToricIdeal K := by
      rw [← comap_rename_deleteEdgeInclusion_edgeToricIdeal G e] at hfI
      exact hfI
    have hf_ne0 : MvPolynomial.rename ι f ≠ 0 :=
      fun h ↦ hf0 (MvPolynomial.rename_injective ι hι (by simpa using h))
    have hγ_mem : (m'.degree f).mapDomain ι ∈
        MvPolynomial.monomialUpperSet (m.initialIdeal (G.edgeToricIdeal K)) := by
      rw [MvPolynomial.mem_monomialUpperSet_iff, ← m.degree_rename hm_compat f]
      exact m.monomial_degree_mem_initialIdeal hf_mem hf_ne0
    obtain ⟨β, hβ_min, hβ_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγ_mem
    have hγe : ((m'.degree f).mapDomain ι) e = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, hx⟩; exact deleteEdgeInclusion_ne G e x hx
    have hβe : β e = 0 := Nat.eq_zero_of_le_zero (hγe ▸ hβ_le e)
    let α : (G.deleteEdges {e.1}).edgeSet →₀ ℕ := β.comapDomain ι hι.injOn
    have hα_map : α.mapDomain ι = β := mapDomain_comapDomain_deleteEdgeInclusion G e hβe
    have hα_le : α ≤ m'.degree f := fun y ↦ by
      have h1 := hβ_le (ι y)
      rw [← hα_map, Finsupp.mapDomain_apply_of_injective hι,
        Finsupp.mapDomain_apply_of_injective hι] at h1
      exact h1
    exact MvPolynomial.monomial_one_mem_of_le hα_le
      (Ideal.subset_span ⟨α, by rw [Set.mem_ofPred_eq, hα_map]; exact hβ_min, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨α, hα_min, rfl⟩
    have hβ_mem : MvPolynomial.monomial (α.mapDomain ι) (1 : K) ∈
        m.initialIdeal (G.edgeToricIdeal K) :=
      (MvPolynomial.mem_monomialUpperSet_iff).mp hα_min.prop
    obtain ⟨f, hfI, hf0, hf_le⟩ := (m.monomial_mem_initialIdeal_iff).mp hβ_mem
    have hαe : (α.mapDomain ι) e = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, hx⟩; exact deleteEdgeInclusion_ne G e x hx
    have hfy : yDegree e f = 0 := by
      rw [hm.yDegree_eq_degree_y f]
      exact Nat.eq_zero_of_le_zero (hαe ▸ hf_le e)
    obtain ⟨f', rfl⟩ := exists_rename_deleteEdgeInclusion_eq_of_yDegree_eq_zero hfy
    have hf'I : f' ∈ (G.deleteEdges {e.1}).edgeToricIdeal K := by
      rw [← comap_rename_deleteEdgeInclusion_edgeToricIdeal G e]; exact hfI
    have hf'0 : f' ≠ 0 := fun h ↦ hf0 (by simp [h])
    rw [m.degree_rename hm_compat f'] at hf_le
    have hdeg_le : m'.degree f' ≤ α := fun y ↦ by
      have h1 := hf_le (ι y)
      rwa [Finsupp.mapDomain_apply_of_injective hι,
        Finsupp.mapDomain_apply_of_injective hι] at h1
    exact MvPolynomial.monomial_one_mem_of_le hdeg_le
      (m'.monomial_degree_mem_initialIdeal hf'I hf'0)

/-- **Sharp repair (`e`-compatible equality in `K[E(G)]`).**
When `m` is `e`-compatible (`IsYCompatible m e`), the extended initial ideal of `I_{G \ e}` equals
the ideal generated by the minimal monomial generators of `in_m(I_G)` not divisible by `e`. -/
theorem initialIdeal_edgeToricIdeal_deleteEdge_of_isYCompatible {V K : Type*} [Field K]
    (G : SimpleGraph V) (e : G.edgeSet) (m : MonomialOrder G.edgeSet) (hm : IsYCompatible m e) :
    let ι := deleteEdgeInclusion G e
    let m' := restrictMonomialOrder m ι (deleteEdgeInclusion_injective G e)
    (m'.initialIdeal ((G.deleteEdges {e.1}).edgeToricIdeal K)).map
        (MvPolynomial.rename ι).toRingHom =
      Ideal.span ((fun β ↦ MvPolynomial.monomial β (1 : K)) ''
        {β ∈ MvPolynomial.minimalMonomialExponents (m.initialIdeal (G.edgeToricIdeal K)) |
          β e = 0}) := by
  classical
  dsimp only
  let ι := deleteEdgeInclusion G e
  have hι := deleteEdgeInclusion_injective G e
  rw [initialIdeal_edgeToricIdeal_deleteEdge_eq_span_of_isYCompatible G e m hm, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨α.mapDomain ι, ⟨hα, ?_⟩, (MvPolynomial.rename_monomial ι α 1).symm⟩
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨x, hx⟩; exact deleteEdgeInclusion_ne G e x hx
  · rintro ⟨β, ⟨hβ, hβe⟩, rfl⟩
    let α : (G.deleteEdges {e.1}).edgeSet →₀ ℕ := β.comapDomain ι hι.injOn
    have hα_map : α.mapDomain ι = β := mapDomain_comapDomain_deleteEdgeInclusion G e hβe
    exact ⟨MvPolynomial.monomial α 1, ⟨α, hα_map.symm ▸ hβ, rfl⟩,
      by rw [MvPolynomial.rename_monomial, hα_map]⟩

/-- **Counterexample to the unstated `e`-compatibility assumption on `C₄`.**
On `G = SimpleGraph.cycleGraph 4` over `ℚ` with the lexicographic order `e₁ > e₂ > e₃ > e₄`
(where `e₁ = s(0,1)`, `e₂ = s(1,2)`, `e₃ = s(2,3)`, `e₄ = s(3,0)`) and deleted edge `e = e₂`,
`in_m(I_G) = ⟨e₁ e₃⟩` has unique minimal generator `e₁ e₃` not divisible by `e₂`, yet
`I_{G \ e₂} = ⊥` and `in_{m'}(I_{G \ e₂}) = ⊥ ≠ ⟨e₁ e₃⟩`. -/
theorem lemma_1_12_part2_counterexample_c4 :
    let G := SimpleGraph.cycleGraph 4
    let e₁ : G.edgeSet := ⟨s(0, 1), by simp [G, SimpleGraph.cycleGraph_adj]⟩
    let e₂ : G.edgeSet := ⟨s(1, 2), by simp [G, SimpleGraph.cycleGraph_adj]⟩
    let e₃ : G.edgeSet := ⟨s(2, 3), by simp [G, SimpleGraph.cycleGraph_adj]⟩
    let e₄ : G.edgeSet := ⟨s(3, 0), by simp only [Fin.isValue, mem_edgeSet]; decide⟩
    ∃ m : MonomialOrder.{0, 0} G.edgeSet,
      let m' := restrictMonomialOrder m (deleteEdgeInclusion G e₂)
        (deleteEdgeInclusion_injective G e₂)
      (Finsupp.single e₄ 1 ≺[m] Finsupp.single e₃ 1 ∧
        Finsupp.single e₃ 1 ≺[m] Finsupp.single e₂ 1 ∧
        Finsupp.single e₂ 1 ≺[m] Finsupp.single e₁ 1) ∧
      ¬ IsYCompatible m e₂ ∧
      G.edgeToricIdeal ℚ =
        Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₃ -
          MvPolynomial.X e₂ * MvPolynomial.X e₄} ∧
      m.initialIdeal (G.edgeToricIdeal ℚ) =
        Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₃} ∧
      MvPolynomial.minimalMonomialExponents (m.initialIdeal (G.edgeToricIdeal ℚ)) =
        {Finsupp.single e₁ 1 + Finsupp.single e₃ 1} ∧
      (G.deleteEdges {e₂.1}).edgeToricIdeal ℚ = ⊥ ∧
      m'.initialIdeal ((G.deleteEdges {e₂.1}).edgeToricIdeal ℚ) = ⊥ ∧
      (m'.initialIdeal ((G.deleteEdges {e₂.1}).edgeToricIdeal ℚ)).map
          (MvPolynomial.rename (deleteEdgeInclusion G e₂)).toRingHom ≠
        Ideal.span ((fun β ↦ MvPolynomial.monomial β (1 : ℚ)) ''
          {β ∈ MvPolynomial.minimalMonomialExponents (m.initialIdeal (G.edgeToricIdeal ℚ)) |
            β e₂ = 0}) := by
  classical
  let G := SimpleGraph.cycleGraph 4
  let e₁ : G.edgeSet := ⟨s(0, 1), by simp [G, SimpleGraph.cycleGraph_adj]⟩
  let e₂ : G.edgeSet := ⟨s(1, 2), by simp [G, SimpleGraph.cycleGraph_adj]⟩
  let e₃ : G.edgeSet := ⟨s(2, 3), by simp [G, SimpleGraph.cycleGraph_adj]⟩
  let e₄ : G.edgeSet := ⟨s(3, 0), by simp only [Fin.isValue, mem_edgeSet]; decide⟩
  have hcases : ∀ x : G.edgeSet, x = e₁ ∨ x = e₂ ∨ x = e₃ ∨ x = e₄ := by
    rintro ⟨xs, hxs⟩
    induction xs using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at hxs
      fin_cases a <;> fin_cases b <;>
        simp only [G, SimpleGraph.cycleGraph_adj] at hxs
      · exact absurd hxs (by decide)
      · exact Or.inl (Subtype.ext rfl)
      · exact absurd hxs (by decide)
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext Sym2.eq_swap)))
      · exact Or.inl (Subtype.ext Sym2.eq_swap)
      · exact absurd hxs (by decide)
      · exact Or.inr (Or.inl (Subtype.ext rfl))
      · exact absurd hxs (by decide)
      · exact absurd hxs (by decide)
      · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
      · exact absurd hxs (by decide)
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))
      · exact absurd hxs (by decide)
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))
      · exact absurd hxs (by decide)
  have hne12 : e₁ ≠ e₂ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne13 : e₁ ≠ e₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne14 : e₁ ≠ e₄ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne23 : e₂ ≠ e₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne24 : e₂ ≠ e₄ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne34 : e₃ ≠ e₄ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  let idx : G.edgeSet → Fin 4 := fun x ↦
    if x = e₁ then 0 else if x = e₂ then 1 else if x = e₃ then 2 else 3
  have hidx1 : idx e₁ = 0 := by simp [idx]
  have hidx2 : idx e₂ = 1 := by simp [idx, hne12.symm]
  have hidx3 : idx e₃ = 2 := by simp [idx, hne13.symm, hne23.symm]
  have hidx4 : idx e₄ = 3 := by simp [idx, hne14.symm, hne24.symm, hne34.symm]
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ by
    rcases hcases x with rfl | rfl | rfl | rfl <;>
      rcases hcases y with rfl | rfl | rfl | rfl <;>
      simp [hidx1, hidx2, hidx3, hidx4] at hxy ⊢
  let m : MonomialOrder.{0, 0} G.edgeSet := restrictMonomialOrder MonomialOrder.lex idx hidx_inj
  let m' := restrictMonomialOrder m (deleteEdgeInclusion G e₂) (deleteEdgeInclusion_injective G e₂)
  have heval : ∀ u : G.edgeSet →₀ ℕ,
      Finsupp.linearCombination ℕ G.edgeExponent u 0 = u e₁ + u e₄ ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 1 = u e₁ + u e₂ ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 2 = u e₂ + u e₃ ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 3 = u e₃ + u e₄ := by
    intro u
    have hu_eq : u = Finsupp.single e₁ (u e₁) + Finsupp.single e₂ (u e₂) +
        Finsupp.single e₃ (u e₃) + Finsupp.single e₄ (u e₄) := by
      ext x
      rcases hcases x with rfl | rfl | rfl | rfl <;>
        simp [hne12, hne13, hne14, hne23, hne24, hne34,
          hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm]
    have hlin_u : Finsupp.linearCombination ℕ G.edgeExponent u =
        u e₁ • G.edgeExponent e₁ + u e₂ • G.edgeExponent e₂ +
        u e₃ • G.edgeExponent e₃ + u e₄ • G.edgeExponent e₄ := by
      conv_lhs => rw [hu_eq]
      simp only [map_add, Finsupp.linearCombination_single]
    rw [hlin_u]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e₁, e₂, e₃, e₄]
  let α₁₃ : G.edgeSet →₀ ℕ := Finsupp.single e₁ 1 + Finsupp.single e₃ 1
  let α₂₄ : G.edgeSet →₀ ℕ := Finsupp.single e₂ 1 + Finsupp.single e₄ 1
  have hα₁₃ : MvPolynomial.monomial α₁₃ (1 : ℚ) = MvPolynomial.X e₁ * MvPolynomial.X e₃ := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hα₂₄ : MvPolynomial.monomial α₂₄ (1 : ℚ) = MvPolynomial.X e₂ * MvPolynomial.X e₄ := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hlin_α : Finsupp.linearCombination ℕ G.edgeExponent α₁₃ =
      Finsupp.linearCombination ℕ G.edgeExponent α₂₄ := by
    ext v
    have h1 := heval α₁₃; have h2 := heval α₂₄
    fin_cases v <;>
      simp [α₁₃, α₂₄, hne12, hne13, hne14, hne23, hne24, hne34,
        hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm] at h1 h2 ⊢ <;>
      omega
  have hI_eq : G.edgeToricIdeal ℚ =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₃ -
        MvPolynomial.X e₂ * MvPolynomial.X e₄} := by
    refine le_antisymm ?_ ?_
    · rw [(isUniversalGroebnerBasis_primitiveBinomialSet ℚ G).ideal_eq_span, Ideal.span_le]
      intro g hg
      rw [primitiveBinomialSet_def] at hg
      rcases hg with ⟨u, v, hprim, rfl⟩
      have hprim' := (isPrimitiveBinomial_def G u v).mp hprim
      have h1 := heval u; have h2 := heval v
      have h0 : u e₁ + u e₄ = v e₁ + v e₄ := by rw [← h1.1, ← h2.1, hprim'.2.1]
      have h1' : u e₁ + u e₂ = v e₁ + v e₂ := by rw [← h1.2.1, ← h2.2.1, hprim'.2.1]
      have h2' : u e₂ + u e₃ = v e₂ + v e₃ := by rw [← h1.2.2.1, ← h2.2.2.1, hprim'.2.1]
      have h3' : u e₃ + u e₄ = v e₃ + v e₄ := by rw [← h1.2.2.2, ← h2.2.2.2, hprim'.2.1]
      by_cases hu1 : 0 < u e₁
      · have hv1 : v e₁ = 0 := hprim.eq_zero_of_pos hu1
        have hv2 : 0 < v e₂ := by omega
        have hu2 : u e₂ = 0 := hprim.symm.eq_zero_of_pos hv2
        have hu3 : 0 < u e₃ := by omega
        have hv3 : v e₃ = 0 := hprim.eq_zero_of_pos hu3
        have hv4 : 0 < v e₄ := by omega
        have hu4 : u e₄ = 0 := hprim.symm.eq_zero_of_pos hv4
        have hle_u : α₁₃ ≤ u := fun x ↦ by
          rcases hcases x with rfl | rfl | rfl | rfl <;>
            simp [α₁₃, hne13, hne23, hne12.symm, hne13.symm, hne14.symm, hne34.symm] <;> omega
        have hle_v : α₂₄ ≤ v := fun x ↦ by
          rcases hcases x with rfl | rfl | rfl | rfl <;>
            simp [α₂₄, hne12, hne14, hne24, hne34, hne23.symm, hne24.symm] <;> omega
        have hne_α : α₁₃ ≠ α₂₄ := fun h ↦ by
          have := congrArg (fun f : G.edgeSet →₀ ℕ ↦ f e₁) h
          simp [α₁₃, α₂₄, hne12, hne13, hne14] at this
        obtain ⟨rfl, rfl⟩ := hprim'.2.2 α₁₃ α₂₄ hne_α hlin_α hle_u hle_v
        rw [hα₁₃, hα₂₄]; exact Ideal.subset_span rfl
      · by_cases hv1 : 0 < v e₁
        · have hu1' : u e₁ = 0 := hprim.symm.eq_zero_of_pos hv1
          have hu2 : 0 < u e₂ := by omega
          have hv2 : v e₂ = 0 := hprim.eq_zero_of_pos hu2
          have hv3 : 0 < v e₃ := by omega
          have hu3 : u e₃ = 0 := hprim.symm.eq_zero_of_pos hv3
          have hu4 : 0 < u e₄ := by omega
          have hv4 : v e₄ = 0 := hprim.eq_zero_of_pos hu4
          have hle_u : α₂₄ ≤ u := fun x ↦ by
            rcases hcases x with rfl | rfl | rfl | rfl <;>
              simp [α₂₄, hne12, hne14, hne24, hne34, hne23.symm, hne24.symm] <;> omega
          have hle_v : α₁₃ ≤ v := fun x ↦ by
            rcases hcases x with rfl | rfl | rfl | rfl <;>
              simp [α₁₃, hne13, hne23, hne12.symm, hne13.symm, hne14.symm, hne34.symm] <;> omega
          have hne_α : α₂₄ ≠ α₁₃ := fun h ↦ by
            have := congrArg (fun f : G.edgeSet →₀ ℕ ↦ f e₁) h
            simp [α₁₃, α₂₄, hne12, hne13, hne14] at this
          obtain ⟨rfl, rfl⟩ := hprim'.2.2 α₂₄ α₁₃ hne_α hlin_α.symm hle_u hle_v
          rw [hα₁₃, hα₂₄, show (MvPolynomial.X e₂ * MvPolynomial.X e₄ -
              MvPolynomial.X e₁ * MvPolynomial.X e₃ : MvPolynomial G.edgeSet ℚ) =
              -(MvPolynomial.X e₁ * MvPolynomial.X e₃ - MvPolynomial.X e₂ * MvPolynomial.X e₄)
            by ring]
          exact Submodule.neg_mem _ (Ideal.subset_span rfl)
        · exfalso; apply hprim'.1; ext x
          have hd : ∀ z : G.edgeSet, u z = 0 ∨ v z = 0 := fun z ↦ by
            by_cases hz : u z = 0
            · exact Or.inl hz
            · exact Or.inr (hprim.eq_zero_of_pos (Nat.pos_of_ne_zero hz))
          have hd2 := hd e₂; have hd3 := hd e₃; have hd4 := hd e₄
          rcases hcases x with rfl | rfl | rfl | rfl <;> omega
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hα₁₃, ← hα₂₄,
        SimpleGraph.mem_edgeToricIdeal_iff, map_sub, SimpleGraph.edgeToricHom_monomial,
        SimpleGraph.edgeToricHom_monomial, hlin_α, sub_self]
  have hα_lt : α₂₄ ≺[m] α₁₃ := by
    rw [restrictMonomialOrder_lt_iff, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩
    simp [α₁₃, α₂₄, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hidx1, hidx2, hidx3, hidx4]
  have hlt_bin : m.leadingTerm (MvPolynomial.X e₁ * MvPolynomial.X e₃ -
      MvPolynomial.X e₂ * MvPolynomial.X e₄ : MvPolynomial G.edgeSet ℚ) =
      MvPolynomial.X e₁ * MvPolynomial.X e₃ := by
    rw [← hα₁₃, ← hα₂₄]
    have hne : α₂₄ ≠ α₁₃ := fun h ↦ (h ▸ hα_lt).false
    have hcoeff : (MvPolynomial.monomial α₁₃ (1 : ℚ) - MvPolynomial.monomial α₂₄ 1).coeff α₁₃ =
        1 := by simp [hne]
    have hdeg : m.degree (MvPolynomial.monomial α₁₃ (1 : ℚ) - MvPolynomial.monomial α₂₄ 1) =
        α₁₃ := by
      apply m.toSyn.injective
      refine le_antisymm (m.degree_le_iff.mpr fun d hd ↦ ?_)
        (m.le_degree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)))
      rcases Finset.mem_union.mp (MvPolynomial.support_sub G.edgeSet _ _ hd) with h1 | h2
      · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)]
      · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)]; exact hα_lt.le
    rw [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, hdeg, hcoeff]
  have hInit : m.initialIdeal (G.edgeToricIdeal ℚ) =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₃} := by
    rw [hI_eq, m.initialIdeal_span_singleton, hlt_bin]
  have hMin : MvPolynomial.minimalMonomialExponents (m.initialIdeal (G.edgeToricIdeal ℚ)) =
      {α₁₃} := by
    have hmem_iff : ∀ γ : G.edgeSet →₀ ℕ,
        γ ∈ MvPolynomial.monomialUpperSet (m.initialIdeal (G.edgeToricIdeal ℚ)) ↔ α₁₃ ≤ γ := by
      intro γ
      rw [MvPolynomial.mem_monomialUpperSet_iff, hInit, ← hα₁₃]
      constructor
      · intro hγ
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hγ
        have hc := congrArg (fun p : MvPolynomial G.edgeSet ℚ ↦ p.coeff γ) hq
        rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          MvPolynomial.coeff_monomial_mul'] at hc
        by_contra hnot
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hc
        exact one_ne_zero hc
      · intro hle
        exact MvPolynomial.monomial_one_mem_of_le hle (Ideal.subset_span rfl)
    ext β
    rw [MvPolynomial.mem_minimalMonomialExponents_iff, Set.mem_singleton_iff]
    constructor
    · intro hβ
      exact le_antisymm (hβ.2 ((hmem_iff α₁₃).mpr le_rfl) ((hmem_iff β).mp hβ.1))
        ((hmem_iff β).mp hβ.1)
    · rintro rfl
      exact ⟨(hmem_iff α₁₃).mpr le_rfl, fun γ hγ _ ↦ (hmem_iff γ).mp hγ⟩
  have hDel_bot : (G.deleteEdges {e₂.1}).edgeToricIdeal ℚ = ⊥ := by
    by_contra hne
    obtain ⟨u', v', hprim'⟩ :=
      (edgeToricIdeal_ne_bot_iff_exists_isPrimitiveBinomial ℚ (G.deleteEdges {e₂.1})).mp hne
    have hprim'' := (isPrimitiveBinomial_def (G.deleteEdges {e₂.1}) u' v').mp hprim'
    let ι := deleteEdgeInclusion G e₂
    let u : G.edgeSet →₀ ℕ := u'.mapDomain ι
    let v : G.edgeSet →₀ ℕ := v'.mapDomain ι
    have hu2 : u e₂ = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, hx⟩; exact deleteEdgeInclusion_ne G e₂ x hx
    have hv2 : v e₂ = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, hx⟩; exact deleteEdgeInclusion_ne G e₂ x hx
    have hlin : Finsupp.linearCombination ℕ G.edgeExponent u =
        Finsupp.linearCombination ℕ G.edgeExponent v := by
      change Finsupp.linearCombination ℕ G.edgeExponent (u'.mapDomain ι) =
        Finsupp.linearCombination ℕ G.edgeExponent (v'.mapDomain ι)
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
      exact hprim''.2.1
    have h1 := heval u; have h2 := heval v
    have h1' : u e₁ + u e₂ = v e₁ + v e₂ := by rw [← h1.2.1, ← h2.2.1, hlin]
    have h2' : u e₂ + u e₃ = v e₂ + v e₃ := by rw [← h1.2.2.1, ← h2.2.2.1, hlin]
    have h3' : u e₃ + u e₄ = v e₃ + v e₄ := by rw [← h1.2.2.2, ← h2.2.2.2, hlin]
    have huv : u = v := by
      ext x; rcases hcases x with rfl | rfl | rfl | rfl <;> omega
    exact hprim''.1 (Finsupp.mapDomain_injective (deleteEdgeInclusion_injective G e₂) huv)
  have hDel_init : m'.initialIdeal ((G.deleteEdges {e₂.1}).edgeToricIdeal ℚ) = ⊥ := by
    rw [hDel_bot, m'.initialIdeal_bot]
  refine ⟨m, ?_, ?_, hI_eq, hInit, hMin, hDel_bot, hDel_init, ?_⟩
  · have hlt_of : ∀ x y : G.edgeSet, idx y < idx x →
        Finsupp.single x 1 ≺[m] Finsupp.single y 1 := by
      intro x y hlt
      rw [restrictMonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
      refine ⟨idx y, fun j hj ↦ ?_, by simp [hlt.ne]⟩
      simp [hj.ne, (lt_trans hj hlt).ne]
    exact ⟨hlt_of e₄ e₃ (by simp [hidx3, hidx4]), hlt_of e₃ e₂ (by simp [hidx2, hidx3]),
      hlt_of e₂ e₁ (by simp [hidx1, hidx2])⟩
  · intro hcompat
    have h1 : Finsupp.single e₁ 1 ≺[m] Finsupp.single e₂ 1 := by
      exact (isYCompatible_def m e₂).mp hcompat _ _ (by simp [hne12.symm])
    have h2 : Finsupp.single e₂ 1 ≺[m] Finsupp.single e₁ 1 := by
      rw [restrictMonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
      exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [hidx1, hidx2]⟩
    exact lt_asymm h1 h2
  · rw [hDel_init, Ideal.map_bot, hMin]
    intro heq
    have hαe₂ : α₁₃ e₂ = 0 := by simp [α₁₃, hne12, hne23.symm]
    have hmem : MvPolynomial.monomial α₁₃ (1 : ℚ) ∈ (⊥ : Ideal (MvPolynomial G.edgeSet ℚ)) := by
      rw [heq]
      exact Ideal.subset_span ⟨α₁₃, ⟨Set.mem_singleton α₁₃, hαe₂⟩, rfl⟩
    rw [Ideal.mem_bot, MvPolynomial.monomial_eq_zero] at hmem
    exact one_ne_zero hmem

end DeletionIdeal

end Papers.arxiv_2502_08069
