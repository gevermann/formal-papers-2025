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

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Papers.arxiv_2502_08069.GraphStructure
public import Papers.arxiv_2502_08069.KMYDecomposition
public import Papers.arxiv_2502_08069.PrimitiveBinomials

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Gröbner Chromatic Number Bounds for Edge Toric Ideals of Simple Graphs

This module formalizes the chromatic number bounds of Section 3 (and Introduction Theorem 0.3) of
`RevisedManuscript.tex` (`arXiv:2502.08069v2`), under standard Lean
axioms inside `namespace Papers.«arxiv-2502.08069»`:

1. **Variable-ideal containment and edge-deletion reduction**: characterizes when a monomial lies in
   a coordinate variable ideal `Ideal.span (MvPolynomial.X '' S)` and when an initial ideal
   `m.initialIdeal I` is contained in `Ideal.span (MvPolynomial.X '' S)`, shows that vanishing of
   `m.initialIdeal I` forces `I = ⊥`, and proves that deleting an edge `e ∈ E` pulls back initial
   ideal containment to the remaining variables in `G.deleteEdges {e.1}`.
2. **Gröbner chromatic bound (Theorem 3.2 / Introduction Theorem 0.3)**: for any finite simple graph
   `G`, field `K`, monomial order `m` on `G.edgeSet`, and finite variable set `E : Finset G.edgeSet`
   with `m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (MvPolynomial.X '' (E : Set G.edgeSet))`,
   `G` is `(E.card + 3)`-colorable and satisfies `G.chromaticNumber ≤ E.card + 3`, together with the
   paper's exact statement for minimal covering variable sets `E`.
3. **Squarefree initial ideal, hypergraph edge ideal, and vertex cover number**:
   associates to any monomial ideal `I` the hypergraph `monomialIdealHypergraph I` on `Set.univ`
   whose hyperedges are the supports of `MvPolynomial.minimalMonomialExponents I`, proves that a
   squarefree monomial ideal equals the edge ideal of `monomialIdealHypergraph I`, identifies its
   (minimal) vertex covers with (minimal) variable sets `T` satisfying
   `I ≤ Ideal.span (MvPolynomial.X '' T)`, and deduces
   `G.chromaticNumber ≤ X.vertexCoverNum + 3` for
   `X = monomialIdealHypergraph (m.initialIdeal (G.edgeToricIdeal K))`.
4. **Principal edge toric ideals (Corollary 3.3)**: every finite simple graph `G` whose edge toric
   ideal `G.edgeToricIdeal K` over a field `K` is principal is `4`-colorable and satisfies
   `G.chromaticNumber ≤ 4`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2502.08069»`:

* `monomial_mem_span_X_image_iff`, `initialIdeal_le_span_X_iff`,
  `eq_bot_of_initialIdeal_eq_bot`, `edgeToricIdeal_eq_bot_of_initialIdeal_eq_bot`.
* `colorable_card_add_three_of_initialIdeal_le`,
  `chromaticNumber_le_card_add_three_of_initialIdeal_le`,
  `colorable_card_add_three_of_minimal`,
  `chromaticNumber_le_card_add_three_of_minimal`.
* `monomialIdealHypergraph`, `monomialIdealHypergraph_def`,
  `vertexSet_monomialIdealHypergraph`, `edgeSet_monomialIdealHypergraph`,
  `mem_edgeSet_monomialIdealHypergraph_iff`,
  `isMonomialIdeal_initialIdeal`,
  `exponentRadical_eq_self_of_mem_minimalMonomialExponents`,
  `eq_span_squarefreeMonomial_monomialIdealHypergraph`,
  `isVertexCover_monomialIdealHypergraph_iff`,
  `isMinimalVertexCover_monomialIdealHypergraph_iff`,
  `chromaticNumber_le_vertexCoverNum_add_three`.
* `colorable_four_of_isPrincipal`, `chromaticNumber_le_four_of_isPrincipal`.

## Source correspondence

Corresponds to `RevisedManuscript.tex` (`arXiv:2502.08069v2`):
* Introduction Theorem 0.3 and Theorem 3.2 (`\label{thm: chromatic_bound}`):
  `colorable_card_add_three_of_initialIdeal_le`,
  `chromaticNumber_le_card_add_three_of_initialIdeal_le`,
  `colorable_card_add_three_of_minimal`, `chromaticNumber_le_card_add_three_of_minimal`.
* Hypergraph edge ideal remark: `monomialIdealHypergraph`,
  `eq_span_squarefreeMonomial_monomialIdealHypergraph`,
  `isVertexCover_monomialIdealHypergraph_iff`,
  `isMinimalVertexCover_monomialIdealHypergraph_iff`,
  `chromaticNumber_le_vertexCoverNum_add_three`.
* Corollary 3.3 (`\label{cor: principal}`): `colorable_four_of_isPrincipal`,
  `chromaticNumber_le_four_of_isPrincipal`.
-/

public section

namespace Papers.arxiv_2502_08069

open MvPolynomial SimpleGraph
open scoped MonomialOrder

/-! ### 1. Variable-ideal containment and edge-deletion reduction -/

section VariableIdealContainment

/-- Over a nontrivial commutative semiring `R`, a monic monomial `monomial α 1` lies in the
coordinate variable ideal `Ideal.span (X '' S)` if and only if some variable `y ∈ S` divides it
(i.e. `0 < α y`). -/
theorem monomial_mem_span_X_image_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    (S : Set σ) (α : σ →₀ ℕ) :
    MvPolynomial.monomial α (1 : R) ∈ Ideal.span (MvPolynomial.X '' S) ↔
      ∃ y ∈ S, 0 < α y := by
  classical
  rw [MvPolynomial.mem_ideal_span_X_image]
  have hsupp : (MvPolynomial.monomial α (1 : R)).support = {α} := by
    ext β
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, eq_comm]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Nat.pos_iff_ne_zero]

/-- Over a field `K`, an initial ideal `m.initialIdeal I` is contained in `Ideal.span (X '' S)`
if and only if the leading exponent of every nonzero element of `I` has positive degree in some
variable `y ∈ S`. -/
theorem initialIdeal_le_span_X_iff {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) (S : Set σ) :
    m.initialIdeal I ≤ Ideal.span (MvPolynomial.X '' S) ↔
      ∀ f ∈ I, f ≠ 0 → ∃ y ∈ S, 0 < (m.degree f) y := by
  refine ⟨fun h f hf hf0 ↦ ?_, fun h ↦ ?_⟩
  · exact (monomial_mem_span_X_image_iff (R := K) S (m.degree f)).mp
      (h (m.monomial_degree_mem_initialIdeal hf hf0))
  · rw [m.initialIdeal_le_iff]
    intro f hf
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hmon : MvPolynomial.monomial (m.degree f) (1 : K) ∈
          Ideal.span (MvPolynomial.X '' S) :=
        (monomial_mem_span_X_image_iff (R := K) S (m.degree f)).mpr (h f hf hf0)
      have hlt : m.leadingTerm f =
          MvPolynomial.C (m.leadingCoeff f) * MvPolynomial.monomial (m.degree f) (1 : K) := by
        rw [MonomialOrder.leadingTerm, MvPolynomial.C_mul_monomial, mul_one]
      rw [hlt]
      exact Ideal.mul_mem_left _ _ hmon

/-- Over any commutative semiring `R`, if `m.initialIdeal I = ⊥` then `I = ⊥`. -/
theorem eq_bot_of_initialIdeal_eq_bot {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ R)} (h : m.initialIdeal I = ⊥) : I = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  have hlt : m.leadingTerm f = 0 := by
    rw [← Ideal.mem_bot, ← h]
    exact m.leadingTerm_mem_initialIdeal hf
  exact (m.leadingTerm_eq_zero_iff f).mp hlt

/-- Over any commutative ring `K`, if the initial ideal of `G.edgeToricIdeal K` vanishes then
`G.edgeToricIdeal K = ⊥`. -/
theorem edgeToricIdeal_eq_bot_of_initialIdeal_eq_bot {V K : Type*} [CommRing K]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet}
    (h : m.initialIdeal (G.edgeToricIdeal K) = ⊥) :
    G.edgeToricIdeal K = ⊥ :=
  eq_bot_of_initialIdeal_eq_bot h

/-- The edge inclusion `(G.deleteEdges {e.1}).edgeSet → G.edgeSet` commutes with `edgeToricHom`, so
`(G.deleteEdges {e.1}).edgeToricIdeal K` equals the contraction of `G.edgeToricIdeal K` along
`MvPolynomial.rename`. -/
private lemma deleteEdges_edgeToricIdeal_eq_comap {V K : Type*} [CommRing K]
    (G : SimpleGraph V) (e : G.edgeSet) :
    let H := G.deleteEdges {e.1}
    let ι : H.edgeSet → G.edgeSet :=
      fun x ↦ ⟨x.1, SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) x.2⟩
    H.edgeToricIdeal K = (G.edgeToricIdeal K).comap (MvPolynomial.rename ι).toRingHom := by
  intro H ι
  have hcomm : ∀ p : MvPolynomial H.edgeSet K,
      G.edgeToricHom K (MvPolynomial.rename ι p) = H.edgeToricHom K p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p x hp =>
      simp only [map_mul, hp, edgeToricHom_X, MvPolynomial.rename_X, ι]
  ext p
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_edgeToricIdeal_iff,
    hcomm]

/-- Pulling back a coordinate variable ideal along an injective `MvPolynomial.rename` yields the
coordinate variable ideal on the preimage of the variable set. -/
private lemma comap_rename_span_X_le {τ σ R : Type*} [CommSemiring R]
    {ι : τ → σ} (hι : Function.Injective ι) (S : Set σ) :
    (Ideal.span (MvPolynomial.X '' S : Set (MvPolynomial σ R))).comap
        (MvPolynomial.rename ι).toRingHom ≤
      Ideal.span (MvPolynomial.X '' {x : τ | ι x ∈ S}) := by
  classical
  intro p hp
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.mem_ideal_span_X_image] at hp
  rw [MvPolynomial.mem_ideal_span_X_image]
  intro β hβ
  have hβ_map : β.mapDomain ι ∈ (MvPolynomial.rename ι p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain ι hι]
    exact MvPolynomial.mem_support_iff.mp hβ
  obtain ⟨y, hyS, hy0⟩ := hp (β.mapDomain ι) hβ_map
  have hy_range : y ∈ Set.range ι := by
    by_contra hnot
    exact hy0 (Finsupp.mapDomain_of_notMem_range β y hnot)
  obtain ⟨x, rfl⟩ := hy_range
  refine ⟨x, hyS, ?_⟩
  rwa [Finsupp.mapDomain_apply_of_injective hι] at hy0

/-- Edge-deletion reduction for initial-ideal containment: if `m.initialIdeal (G.edgeToricIdeal K)`
is contained in `Ideal.span (X '' E)`, then deleting `e ∈ G.edgeSet` yields
`m'.initialIdeal (H.edgeToricIdeal K) ≤ Ideal.span (X '' {x | ι x ∈ E})` for the restricted
monomial order `m'`. -/
private lemma initialIdeal_deleteEdges_le_span_X {V K : Type*} [Field K]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet} {E : Set G.edgeSet}
    (hI : m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (MvPolynomial.X '' E))
    (e : G.edgeSet) :
    let H := G.deleteEdges {e.1}
    let ι : H.edgeSet → G.edgeSet :=
      fun x ↦ ⟨x.1, SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) x.2⟩
    let hι : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h)
    let m' := restrictMonomialOrder m ι hι
    m'.initialIdeal (H.edgeToricIdeal K) ≤
      Ideal.span (MvPolynomial.X '' {x : H.edgeSet | ι x ∈ E}) := by
  intro H ι hι m'
  rw [deleteEdges_edgeToricIdeal_eq_comap G e]
  calc m'.initialIdeal ((G.edgeToricIdeal K).comap (MvPolynomial.rename ι).toRingHom)
      ≤ (m.initialIdeal (G.edgeToricIdeal K)).comap (MvPolynomial.rename ι).toRingHom :=
        MonomialOrder.initialIdeal_comap_rename_le (restrictMonomialOrder_le_iff m hι)
          (G.edgeToricIdeal K)
    _ ≤ (Ideal.span (MvPolynomial.X '' E)).comap (MvPolynomial.rename ι).toRingHom :=
        Ideal.comap_mono hI
    _ ≤ Ideal.span (MvPolynomial.X '' {x : H.edgeSet | ι x ∈ E}) :=
        comap_rename_span_X_le hι E

end VariableIdealContainment

/-! ### 2. Gröbner Chromatic Number Bound (Theorem 3.2 / Introduction Theorem 0.3) -/

section ChromaticBoundTheorem

/-- **General Gröbner colorability bound.** For any field `K`, finite simple graph `G`, monomial
order `m` on `G.edgeSet`, and finite set of edge variables `E` such that
`m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (X '' E)`, `G` is `(E.card + 3)`-colorable. -/
theorem colorable_card_add_three_of_initialIdeal_le {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet} {E : Finset G.edgeSet}
    (hI : m.initialIdeal (G.edgeToricIdeal K) ≤
      Ideal.span (MvPolynomial.X '' (E : Set G.edgeSet))) :
    G.Colorable (E.card + 3) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) (m : MonomialOrder G.edgeSet) (E : Finset G.edgeSet),
      E.card = n →
      m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (MvPolynomial.X '' (E : Set G.edgeSet)) →
      G.Colorable (n + 3) from
    h E.card G m E rfl hI
  intro n
  induction n with
  | zero =>
    intro G m E hcard hle
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, le_bot_iff] at hle
    have hbot : G.edgeToricIdeal K = ⊥ := edgeToricIdeal_eq_bot_of_initialIdeal_eq_bot hle
    simpa using colorable_three_of_edgeToricIdeal_eq_bot hbot
  | succ k ih =>
    intro G m E hcard hle
    obtain ⟨e, heE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    let H := G.deleteEdges {e.1}
    let ι : H.edgeSet → G.edgeSet :=
      fun x ↦ ⟨x.1, SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) x.2⟩
    have hι : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h)
    let m' := restrictMonomialOrder m ι hι
    let E' : Finset H.edgeSet := (E.erase e).preimage ι hι.injOn
    have hE'_coe : (E' : Set H.edgeSet) = {x : H.edgeSet | ι x ∈ (E : Set G.edgeSet)} := by
      ext x
      simp only [E', Finset.mem_coe, Finset.mem_preimage, Finset.mem_erase, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
      intro hxe
      have hval : x.1 = e.1 := congrArg Subtype.val hxe
      have hx_del : x.1 ∈ G.edgeSet \ ({e.1} : Set (Sym2 V)) := by
        simpa [H, SimpleGraph.edgeSet_deleteEdges] using x.2
      exact hx_del.2 (Set.mem_singleton_iff.mpr hval)
    have hE'_img : E'.image ι = E.erase e := by
      ext y
      simp only [E', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨hyne, hyE⟩
        have hy_del : y.1 ∈ H.edgeSet := by
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨y.2, fun hye ↦ hyne (Subtype.ext (Set.mem_singleton_iff.mp hye))⟩
        exact ⟨⟨y.1, hy_del⟩, ⟨hyne, hyE⟩, Subtype.ext rfl⟩
    have hE'_card : E'.card = k := by
      rw [← Finset.card_image_of_injective E' hι, hE'_img, Finset.card_erase_of_mem heE, hcard]
      omega
    have hle' : m'.initialIdeal (H.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (E' : Set H.edgeSet)) := by
      rw [hE'_coe]
      exact initialIdeal_deleteEdges_le_span_X hle e
    have hcolH : H.Colorable (k + 3) := ih H m' E' hE'_card hle'
    have hcolG : G.Colorable ((k + 3) + 1) := colorable_of_deleteEdges_singleton hcolH
    rwa [show k + 1 + 3 = (k + 3) + 1 by omega]

/-- **General Gröbner chromatic number bound.** For any field `K`, finite simple graph `G`,
monomial order `m` on `G.edgeSet`, and finite set `E : Finset G.edgeSet` with
`m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (X '' E)`, `G.chromaticNumber ≤ E.card + 3`. -/
theorem chromaticNumber_le_card_add_three_of_initialIdeal_le {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet} {E : Finset G.edgeSet}
    (hI : m.initialIdeal (G.edgeToricIdeal K) ≤
      Ideal.span (MvPolynomial.X '' (E : Set G.edgeSet))) :
    G.chromaticNumber ≤ E.card + 3 := by
  have hcol := colorable_card_add_three_of_initialIdeal_le hI
  simpa [Nat.cast_add] using hcol.chromaticNumber_le

/-- **Theorem 3.2 / Introduction Theorem 0.3 (colorability form).** If `G` is a finite simple
graph (connectedness is not needed), `m` is a monomial order on `G.edgeSet`, and
`E : Finset G.edgeSet` is a minimal set of variables with
`m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (X '' E)`, then `G` is `(E.card + 3)`-colorable.
-/
theorem colorable_card_add_three_of_minimal {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet} {E : Finset G.edgeSet}
    (hmin : Minimal (fun S : Finset G.edgeSet ↦
      m.initialIdeal (G.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (S : Set G.edgeSet))) E) :
    G.Colorable (E.card + 3) :=
  colorable_card_add_three_of_initialIdeal_le hmin.prop

/-- **Theorem 3.2 / Introduction Theorem 0.3.** If `G` is a finite simple graph (connectedness is
not needed), `m` is a monomial order on `G.edgeSet`, and `E : Finset G.edgeSet` is a minimal set
of variables with `m.initialIdeal (G.edgeToricIdeal K) ≤ Ideal.span (X '' E)`, then
`G.chromaticNumber ≤ E.card + 3`. -/
theorem chromaticNumber_le_card_add_three_of_minimal {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet} {E : Finset G.edgeSet}
    (hmin : Minimal (fun S : Finset G.edgeSet ↦
      m.initialIdeal (G.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (S : Set G.edgeSet))) E) :
    G.chromaticNumber ≤ E.card + 3 := by
  have hcol := colorable_card_add_three_of_minimal hmin
  simpa [Nat.cast_add] using hcol.chromaticNumber_le

end ChromaticBoundTheorem

/-! ### 3. Squarefree Initial Ideals, Hypergraph Edge Ideals, and Vertex Cover Number -/

section SquarefreeHypergraph

/-- The hypergraph associated to a monomial ideal `I : Ideal (MvPolynomial σ R)`: its vertex set is
`Set.univ` and its hyperedges are the supports `(α.support : Set σ)` of the minimal monomial
exponents `α ∈ MvPolynomial.minimalMonomialExponents I`. -/
noncomputable def monomialIdealHypergraph {σ R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) : Hypergraph σ where
  vertexSet := Set.univ
  edgeSet := (fun α : σ →₀ ℕ ↦ (α.support : Set σ)) '' MvPolynomial.minimalMonomialExponents I
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `monomialIdealHypergraph`. -/
theorem monomialIdealHypergraph_def {σ R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) :
    monomialIdealHypergraph I =
      { vertexSet := Set.univ
        edgeSet :=
          (fun α : σ →₀ ℕ ↦ (α.support : Set σ)) '' MvPolynomial.minimalMonomialExponents I
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  rfl

/-- The vertex set of `monomialIdealHypergraph I` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_monomialIdealHypergraph {σ R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) :
    (monomialIdealHypergraph I).vertexSet = Set.univ := by
  rfl

/-- The hyperedge set of `monomialIdealHypergraph I` is the image of
`MvPolynomial.minimalMonomialExponents I` under support. -/
theorem edgeSet_monomialIdealHypergraph {σ R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) :
    (monomialIdealHypergraph I).edgeSet =
      (fun α : σ →₀ ℕ ↦ (α.support : Set σ)) '' MvPolynomial.minimalMonomialExponents I := by
  rfl

/-- Membership in the hyperedge set of `monomialIdealHypergraph I`. -/
@[simp, grind =]
theorem mem_edgeSet_monomialIdealHypergraph_iff {σ R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial σ R)} {e : Set σ} :
    e ∈ (monomialIdealHypergraph I).edgeSet ↔
      ∃ α ∈ MvPolynomial.minimalMonomialExponents I, (α.support : Set σ) = e :=
  Iff.rfl

/-- Over a field `K`, every initial ideal `m.initialIdeal I` is a monomial ideal. -/
theorem isMonomialIdeal_initialIdeal {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (m.initialIdeal I) := by
  rw [m.initialIdeal_eq_span_monomial]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Every minimal monomial exponent `α` of a squarefree monomial ideal over a nontrivial commutative
semiring is squarefree (`exponentRadical α = α`, so `∀ i, α i ≤ 1`). -/
theorem exponentRadical_eq_self_of_mem_minimalMonomialExponents {σ R : Type*}
    [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsSquarefreeMonomialIdeal I)
    {α : σ →₀ ℕ} (hα : α ∈ MvPolynomial.minimalMonomialExponents I) :
    MvPolynomial.exponentRadical α = α := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.isSquarefreeMonomialIdeal_iff.mp hI
  let B : Set (σ →₀ ℕ) := (fun S : Finset σ ↦ S.sum fun i ↦ Finsupp.single i 1) '' s
  have hB : I = Ideal.span ((fun β : σ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) '' B) := by
    rw [hs]
    congr 1
    ext p
    simp only [B, Set.mem_image, exists_exists_and_eq_and,
      MvPolynomial.squarefreeMonomial_eq_monomial]
  obtain ⟨S, _, rfl⟩ :=
    MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hB hα
  ext i
  rw [MvPolynomial.exponentRadical_apply]
  have hsum : ∀ T : Finset σ, (∑ x ∈ T, Finsupp.single x (1 : ℕ)) i = if i ∈ T then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia, eq_comm]
  change min ((∑ x ∈ S, Finsupp.single x (1 : ℕ)) i) 1 = (∑ x ∈ S, Finsupp.single x (1 : ℕ)) i
  rw [hsum S]
  split_ifs <;> simp

/-- Every minimal monomial generator of a squarefree monomial ideal equals the squarefree monomial
associated to its support, so `I` is the hypergraph edge ideal of `monomialIdealHypergraph I`. -/
theorem eq_span_squarefreeMonomial_monomialIdealHypergraph {σ R : Type*}
    [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsSquarefreeMonomialIdeal I) :
    I = Ideal.span {p : MvPolynomial σ R |
      ∃ s : Finset σ, (s : Set σ) ∈ (monomialIdealHypergraph I).edgeSet ∧
        p = MvPolynomial.squarefreeMonomial R s} := by
  conv_lhs => rw [hI.isMonomialIdeal.eq_span_minimalMonomialExponents]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_edgeSet_monomialIdealHypergraph_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α.support, ⟨α, hα, rfl⟩, ?_⟩
    rw [← MvPolynomial.monomial_exponentRadical_eq_squarefreeMonomial,
      exponentRadical_eq_self_of_mem_minimalMonomialExponents hI hα]
  · rintro ⟨s, ⟨α, hα, hαs⟩, rfl⟩
    have hs : α.support = s := Finset.coe_injective hαs
    refine ⟨α, hα, ?_⟩
    rw [← hs, ← MvPolynomial.monomial_exponentRadical_eq_squarefreeMonomial,
      exponentRadical_eq_self_of_mem_minimalMonomialExponents hI hα]

/-- A subset `T : Set σ` is a vertex cover of `monomialIdealHypergraph I` if and only if
`I ≤ Ideal.span (X '' T)`, for any monomial ideal `I` over a nontrivial commutative semiring. -/
theorem isVertexCover_monomialIdealHypergraph_iff {σ R : Type*}
    [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (T : Set σ) :
    (monomialIdealHypergraph I).IsVertexCover T ↔
      I ≤ Ideal.span (MvPolynomial.X '' T) := by
  rw [Hypergraph.isVertexCover_iff]
  conv_rhs => rw [hI.eq_span_minimalMonomialExponents, Ideal.span_le]
  refine ⟨fun h p hp ↦ ?_, fun h e he ↦ ?_⟩
  · rcases hp with ⟨α, hα, rfl⟩
    obtain ⟨y, hyα, hyT⟩ := h (α.support : Set σ) ⟨α, hα, rfl⟩
    refine (monomial_mem_span_X_image_iff (R := R) T α).mpr ⟨y, hyT, ?_⟩
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hyα))
  · rcases he with ⟨α, hα, rfl⟩
    obtain ⟨y, hyT, hypos⟩ :=
      (monomial_mem_span_X_image_iff (R := R) T α).mp (h ⟨α, hα, rfl⟩)
    exact ⟨y, Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hypos.ne'), hyT⟩

/-- A subset `T : Set σ` is a minimal vertex cover of `monomialIdealHypergraph I` if and only if
`T` is minimal with respect to `I ≤ Ideal.span (X '' T)`. -/
theorem isMinimalVertexCover_monomialIdealHypergraph_iff {σ R : Type*}
    [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (T : Set σ) :
    (monomialIdealHypergraph I).IsMinimalVertexCover T ↔
      Minimal (fun S : Set σ ↦ I ≤ Ideal.span (MvPolynomial.X '' S)) T := by
  rw [Hypergraph.isMinimalVertexCover_def]
  have hfun : (monomialIdealHypergraph I).IsVertexCover =
      (fun S : Set σ ↦ I ≤ Ideal.span (MvPolynomial.X '' S)) :=
    funext fun S ↦ propext (isVertexCover_monomialIdealHypergraph_iff hI S)
  rw [hfun]

/-- **Hypergraph edge ideal remark.** When `m.initialIdeal (G.edgeToricIdeal K)` is squarefree,
its associated
hypergraph `X := monomialIdealHypergraph (m.initialIdeal (G.edgeToricIdeal K))` satisfies
`G.chromaticNumber ≤ X.vertexCoverNum + 3`. -/
theorem chromaticNumber_le_vertexCoverNum_add_three {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {m : MonomialOrder G.edgeSet}
    (hsq : MvPolynomial.IsSquarefreeMonomialIdeal (m.initialIdeal (G.edgeToricIdeal K))) :
    G.chromaticNumber ≤
      (monomialIdealHypergraph (m.initialIdeal (G.edgeToricIdeal K))).vertexCoverNum + 3 := by
  classical
  let X := monomialIdealHypergraph (m.initialIdeal (G.edgeToricIdeal K))
  change G.chromaticNumber ≤ X.vertexCoverNum + 3
  by_cases htop : X.vertexCoverNum = ⊤
  · simp [htop]
  · have hS_ne : (Set.encard '' {T : Set G.edgeSet | X.IsVertexCover T}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply htop
      rw [Hypergraph.vertexCoverNum_def, hempty, sInf_empty]
    have hmem : X.vertexCoverNum ∈ Set.encard '' {T : Set G.edgeSet | X.IsVertexCover T} := by
      rw [Hypergraph.vertexCoverNum_def]
      exact csInf_mem hS_ne
    obtain ⟨T, hT, hTcard⟩ := hmem
    have hTfin : T.Finite := Set.toFinite T
    let E : Finset G.edgeSet := hTfin.toFinset
    have hE_coe : (E : Set G.edgeSet) = T := Set.Finite.coe_toFinset hTfin
    have hle : m.initialIdeal (G.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (E : Set G.edgeSet)) := by
      rw [hE_coe]
      exact (isVertexCover_monomialIdealHypergraph_iff hsq.isMonomialIdeal T).mp hT
    have hbound := chromaticNumber_le_card_add_three_of_initialIdeal_le hle
    have hcard_eq : (E.card : ℕ∞) = X.vertexCoverNum := by
      rw [← hTcard, ← hE_coe, Set.encard_coe_eq_coe_finsetCard]
    rwa [hcard_eq] at hbound

end SquarefreeHypergraph

/-! ### 4. Principal Edge Toric Ideals (Corollary 3.3) -/

section PrincipalToricIdeal

private lemma eq_C_leadingCoeff_of_degree_eq_zero {σ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {f : MvPolynomial σ R} (h0 : m.degree f = 0) :
    f = MvPolynomial.C (m.leadingCoeff f) := by
  classical
  ext α
  rw [MvPolynomial.coeff_C]
  split_ifs with hα
  · subst hα
    rw [MonomialOrder.leadingCoeff, h0]
  · by_contra hne
    have hle : m.toSyn α ≤ m.toSyn 0 := h0 ▸ m.le_degree (MvPolynomial.mem_support_iff.mpr hne)
    exact hα (m.toSyn.injective (le_antisymm hle (by simp))).symm

/-- **Corollary 3.3 (colorability form).** If `G` is a finite simple graph whose edge toric ideal
`G.edgeToricIdeal K` over a field `K` is principal, then `G` is `4`-colorable. -/
theorem colorable_four_of_isPrincipal {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hprin : (G.edgeToricIdeal K).IsPrincipal) :
    G.Colorable 4 := by
  classical
  obtain ⟨⟨f, hf⟩⟩ := hprin
  have hI_eq : G.edgeToricIdeal K = Ideal.span {f} := by
    simpa [Submodule.span_singleton_eq_span_singleton] using hf
  by_cases hf0 : f = 0
  · have hbot : G.edgeToricIdeal K = ⊥ := by
      rw [hI_eq, hf0, Ideal.span_singleton_eq_bot]
    exact (colorable_three_of_edgeToricIdeal_eq_bot hbot).mono (by omega)
  · obtain ⟨n, ⟨eEquiv⟩⟩ := Finite.exists_equiv_fin G.edgeSet
    let m : MonomialOrder G.edgeSet :=
      restrictMonomialOrder MonomialOrder.lex eEquiv eEquiv.injective
    have hdeg_ne : m.degree f ≠ 0 := by
      intro hdeg0
      have hfC : f = MvPolynomial.monomial (0 : G.edgeSet →₀ ℕ) (m.leadingCoeff f) := by
        simpa [MvPolynomial.monomial_zero'] using eq_C_leadingCoeff_of_degree_eq_zero hdeg0
      have hfmem : f ∈ G.edgeToricIdeal K := by
        rw [hI_eq]
        exact Ideal.subset_span (Set.mem_singleton f)
      rw [hfC] at hfmem
      exact monomial_notMem_edgeToricIdeal (m.leadingCoeff_ne_zero_iff.mpr hf0) hfmem
    obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr hdeg_ne
    have he_pos : 0 < (m.degree f) e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
    have hle : m.initialIdeal (G.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (({e} : Finset G.edgeSet) : Set G.edgeSet)) := by
      rw [hI_eq, m.initialIdeal_span_singleton, Ideal.span_le, Set.singleton_subset_iff]
      have hmon : MvPolynomial.monomial (m.degree f) (1 : K) ∈
          Ideal.span (MvPolynomial.X '' (({e} : Finset G.edgeSet) : Set G.edgeSet)) :=
        (monomial_mem_span_X_image_iff (R := K) _ _).mpr ⟨e, by simp, he_pos⟩
      have hlt : m.leadingTerm f =
          MvPolynomial.C (m.leadingCoeff f) * MvPolynomial.monomial (m.degree f) (1 : K) := by
        rw [MonomialOrder.leadingTerm, MvPolynomial.C_mul_monomial, mul_one]
      rw [hlt]
      exact Ideal.mul_mem_left _ _ hmon
    simpa using colorable_card_add_three_of_initialIdeal_le hle

/-- **Corollary 3.3.** If `G` is a finite simple graph whose edge toric ideal `G.edgeToricIdeal K`
over a field `K` is principal, then `G.chromaticNumber ≤ 4`. -/
theorem chromaticNumber_le_four_of_isPrincipal {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hprin : (G.edgeToricIdeal K).IsPrincipal) :
    G.chromaticNumber ≤ 4 :=
  (colorable_four_of_isPrincipal hprin).chromaticNumber_le

end PrincipalToricIdeal

end Papers.arxiv_2502_08069
