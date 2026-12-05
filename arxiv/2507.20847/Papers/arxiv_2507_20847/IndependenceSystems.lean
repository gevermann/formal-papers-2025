/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20847.BinomialSeries
public import Papers.arxiv_2507_20847.CycleColoring
public import Papers.arxiv_2507_20847.DefsArrangement
public import Papers.arxiv_2507_20847.DefsHypergraph
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2507_20847.ArrangementColoring

/-!
# Independence Systems, Graph Non-Negativity, Even Hypergraphs, and Cycle Bridge

Formalization of Section 5bis, Section 6 Corollary 3, Section 7, and the polynomial identity
bridge for Read's cycle formula of `arXiv:2507.20847v2` on standard Lean axioms:

1. **Independence systems and simplicial complexes (§5bis, Proposition `indsys`, examples, and
   theorem)**:
   `complexHypergraph_hasNonemptyEdges`, `isIndepSet_complexHypergraph_iff`,
   `indepFinset_complexHypergraph`, `isSimpleHypergraph_complexHypergraph_iff`,
   `indepSystemOfComplex_complexOfIndepSystem`, `complexOfIndepSystem_indepSystemOfComplex`,
   `indepSystemEquivPreAbstractSimplicialComplex`, `indepExample1`, `indepExample2`,
   `subsetSeries_eq_markedIndepSeries_complexHypergraph`, and
   `coeff_subsetSeriesPow_eq_eval_markedChromaticPoly`.
2. **Non-negativity for simple graphs (§6, Corollary 3 `graphnonnegative`)**:
   `finrank_quot_hypergraphArrMat_of_card_two`, `markedArrChromaticPoly_hypergraphOfGraph_eq`,
   `seriesNonneg_evalNegX_hypergraphOfGraph_neg_int`, and
   `seriesNonneg_evalNegX_hypergraphOfGraph_neg_nat`.
3. **Power-series non-negativity and even hypergraphs (§7, Observation and Proposition)**:
   `seriesNonneg_one`, `seriesNonneg_mul`, `seriesNonneg_pow`,
   `seriesNonneg_evalNegX_forall_neg_nat_iff`, and
   `isEvenHypergraph_of_seriesNonneg_evalNegX_neg_one`.
4. **Non-vacuity and sharpness witnesses (§6–§7)**:
   `isEvenHypergraph_hypergraphOfGraph`, `nonvacuity_completeGraph_three`, and
   `witness_singleEdgeHypergraph_three_not_seriesNonneg`.
5. **Read's cycle formula polynomial identity (§4 bridge)**:
   `markedChromaticPoly_cycleGraph_eq_readCyclePoly`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`):
  Section 4 (lines 1031–1042), Section 5bis (lines 1262–1370), Section 6 Corollary 3
  (lines 1706–1712), Section 7 (lines 1714–1730).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Hypergraph Finset Polynomial
open MvPowerSeries HyperplaneArrangement
open Module (finrank)

/-! ### 1. Independence Systems and Simplicial Complexes (§5bis) -/

section IndependenceSystems

/-- If `𝒜` is an independence system on `Fin n`, then every edge of `complexHypergraph 𝒜` is
nonempty (since `∅ ∈ 𝒜`). -/
theorem complexHypergraph_hasNonemptyEdges {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsIndepSystem 𝒜) : (complexHypergraph 𝒜).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  intro e he
  rcases mem_edgeSet_complexHypergraph_iff.mp he with ⟨A, hA_not, _, rfl⟩
  have hAne : A ≠ ∅ := fun h ↦ hA_not (h ▸ (isIndepSystem_iff.mp h𝒜).1)
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
  exact ⟨v, hv⟩

/-- For any independence system `𝒜` on `Fin n`, a subset `A` is independent in
`complexHypergraph 𝒜` if and only if `A ∈ 𝒜`. -/
theorem isIndepSet_complexHypergraph_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsIndepSystem 𝒜) {A : Finset (Fin n)} :
    IsIndepSet (complexHypergraph 𝒜) A ↔ A ∈ 𝒜 := by
  constructor
  · intro hA
    by_contra hA_not
    let bad : Finset (Finset (Fin n)) := Finset.univ.filter fun B ↦ B ⊆ A ∧ B ∉ 𝒜
    have hbad_ne : bad.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, le_rfl, hA_not⟩⟩
    obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image bad Finset.card hbad_ne
    have hB_filt := Finset.mem_filter.mp hB_mem
    have hB_sub : B ⊆ A := hB_filt.2.1
    have hB_not : B ∉ 𝒜 := hB_filt.2.2
    have hB_edge : (B : Set (Fin n)) ∈ E(complexHypergraph 𝒜) := by
      refine mem_edgeSet_complexHypergraph_iff.mpr ⟨B, hB_not, fun C hCB ↦ ?_, rfl⟩
      by_contra hC_not
      have hC_bad : C ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ C, hCB.le.trans hB_sub, hC_not⟩
      have hle := hB_min C hC_bad
      have hlt := Finset.card_lt_card hCB
      omega
    exact (isIndepSet_iff.mp hA) (B : Set (Fin n)) hB_edge (Finset.coe_subset.mpr hB_sub)
  · intro hA
    rw [isIndepSet_iff]
    intro e he hsub
    rcases mem_edgeSet_complexHypergraph_iff.mp he with ⟨B, hB_not, _, rfl⟩
    exact hB_not ((isIndepSystem_iff.mp h𝒜).2 A hA B (Finset.coe_subset.mp hsub))

/-- For any independence system `𝒜`, the independent finsets of `complexHypergraph 𝒜` equal `𝒜`. -/
theorem indepFinset_complexHypergraph {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsIndepSystem 𝒜) : indepFinset (complexHypergraph 𝒜) = 𝒜 := by
  ext A
  rw [mem_indepFinset_iff, isIndepSet_complexHypergraph_iff h𝒜]

/-- For an independence system `𝒜` on `Fin n`, all singletons belong to `𝒜` if and only if
`complexHypergraph 𝒜` is a simple hypergraph. -/
theorem isSimpleHypergraph_complexHypergraph_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsIndepSystem 𝒜) :
    (∀ v : Fin n, ({v} : Finset (Fin n)) ∈ 𝒜) ↔ IsSimpleHypergraph (complexHypergraph 𝒜) := by
  constructor
  · intro hsing
    refine (isSimpleHypergraph_iff.mpr ⟨complexHypergraph_vertexSet 𝒜, ?_, ?_⟩)
    · intro e he
      rcases mem_edgeSet_complexHypergraph_iff.mp he with ⟨A, hA_not, _, rfl⟩
      rw [Set.ncard_coe_finset]
      by_contra hlt
      have hle : A.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · exact hA_not (Finset.card_eq_zero.mp h0 ▸ (isIndepSystem_iff.mp h𝒜).1)
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact hA_not (hsing v)
    · intro e he f hf hsub
      rcases mem_edgeSet_complexHypergraph_iff.mp he with ⟨A, hA_not, _, rfl⟩
      rcases mem_edgeSet_complexHypergraph_iff.mp hf with ⟨B, _, hB_min, rfl⟩
      have hAB : A ⊆ B := Finset.coe_subset.mp hsub
      by_contra hne
      have hssub : A ⊂ B :=
        lt_of_le_of_ne hAB fun h ↦ hne (congrArg (fun X : Finset (Fin n) ↦ (X : Set (Fin n))) h)
      exact hA_not (hB_min A hssub)
  · intro hsimp v
    exact (isIndepSet_complexHypergraph_iff h𝒜).mp
      (IsIndepSet.singleton_of_isSimple hsimp v)

/-- Round-trip identity `indepSystemOfComplex (complexOfIndepSystem 𝒜 h𝒜) = 𝒜`. -/
@[simp] theorem indepSystemOfComplex_complexOfIndepSystem {n : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜) :
    indepSystemOfComplex (complexOfIndepSystem 𝒜 h𝒜) = 𝒜 := by
  ext A
  rw [mem_indepSystemOfComplex_iff, mem_complexOfIndepSystem_iff]
  constructor
  · rintro (rfl | ⟨hA, _⟩)
    · exact (isIndepSystem_iff.mp h𝒜).1
    · exact hA
  · intro hA
    by_cases hne : A.Nonempty
    · exact Or.inr ⟨hA, hne⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- Round-trip identity `complexOfIndepSystem (indepSystemOfComplex K) _ = K`. -/
@[simp] theorem complexOfIndepSystem_indepSystemOfComplex {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) :
    complexOfIndepSystem (indepSystemOfComplex K) (isIndepSystem_indepSystemOfComplex K) = K := by
  ext A
  change A ∈ complexOfIndepSystem (indepSystemOfComplex K)
    (isIndepSystem_indepSystemOfComplex K) ↔ A ∈ K
  rw [mem_complexOfIndepSystem_iff, mem_indepSystemOfComplex_iff]
  constructor
  · rintro ⟨rfl | hAK, hne⟩
    · exact (Finset.not_nonempty_empty hne).elim
    · exact hAK
  · intro hAK
    exact ⟨Or.inr hAK, (K.isRelLowerSet_faces hAK).1⟩

/-- Canonical bijection between independence systems on `Fin n` and
`PreAbstractSimplicialComplex (Fin n)`. -/
noncomputable def indepSystemEquivPreAbstractSimplicialComplex (n : ℕ) :
    {𝒜 : Finset (Finset (Fin n)) // IsIndepSystem 𝒜} ≃ PreAbstractSimplicialComplex (Fin n) where
  toFun 𝒜 := complexOfIndepSystem 𝒜.1 𝒜.2
  invFun K := ⟨indepSystemOfComplex K, isIndepSystem_indepSystemOfComplex K⟩
  left_inv 𝒜 := Subtype.ext (indepSystemOfComplex_complexOfIndepSystem 𝒜.2)
  right_inv K := complexOfIndepSystem_indepSystemOfComplex K

@[simp] theorem indepSystemEquivPreAbstractSimplicialComplex_apply {n : ℕ}
    (𝒜 : {𝒜 : Finset (Finset (Fin n)) // IsIndepSystem 𝒜}) :
    indepSystemEquivPreAbstractSimplicialComplex n 𝒜 = complexOfIndepSystem 𝒜.1 𝒜.2 := by
  rfl

@[simp] theorem indepSystemEquivPreAbstractSimplicialComplex_symm_apply {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) :
    ((indepSystemEquivPreAbstractSimplicialComplex n).symm K).1 = indepSystemOfComplex K := by
  rfl

/-- Concrete independence system on `Fin 3`: `{∅, {0}, {1}, {2}, {0, 1}, {1, 2}}`. -/
def indepExample1 : Finset (Finset (Fin 3)) :=
  {∅, {0}, {1}, {2}, {0, 1}, {1, 2}}

lemma indepExample1_def :
    indepExample1 = ({∅, {0}, {1}, {2}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := by rfl

theorem isIndepSystem_indepExample1 : IsIndepSystem indepExample1 := by
  rw [isIndepSystem_iff, indepExample1_def]
  decide

theorem edgeSet_complexHypergraph_indepExample1 :
    E(complexHypergraph indepExample1) = {({0, 2} : Set (Fin 3))} := by
  have hmin : (Finset.univ.filter fun A : Finset (Fin 3) ↦
      A ∉ indepExample1 ∧ ∀ B : Finset (Fin 3), B ⊂ A → B ∈ indepExample1) = {{0, 2}} := by
    rw [indepExample1_def]; decide
  ext e
  rw [mem_edgeSet_complexHypergraph_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA_not, hA_min, rfl⟩
    have hA_mem : A ∈ ({({0, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
      rw [← hmin, Finset.mem_filter]; exact ⟨Finset.mem_univ A, hA_not, hA_min⟩
    rw [Finset.mem_singleton.mp hA_mem]; simp
  · rintro rfl
    have hmem : ({0, 2} : Finset (Fin 3)) ∈ Finset.univ.filter fun A : Finset (Fin 3) ↦
        A ∉ indepExample1 ∧ ∀ B : Finset (Fin 3), B ⊂ A → B ∈ indepExample1 := by
      rw [hmin]; simp
    obtain ⟨_, hnot, hsub⟩ := Finset.mem_filter.mp hmem
    exact ⟨{0, 2}, hnot, hsub, by simp⟩

/-- Concrete independence system on `Fin 4`:
`{∅, {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {0, 2}}`. -/
def indepExample2 : Finset (Finset (Fin 4)) :=
  {∅, {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {0, 2}}

lemma indepExample2_def :
    indepExample2 =
      ({∅, {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))) := by rfl

theorem isIndepSystem_indepExample2 : IsIndepSystem indepExample2 := by
  rw [isIndepSystem_iff, indepExample2_def]
  decide

theorem edgeSet_complexHypergraph_indepExample2 :
    E(complexHypergraph indepExample2) =
      {({0, 3} : Set (Fin 4)), {1, 3}, {2, 3}, {0, 1, 2}} := by
  have hmin : (Finset.univ.filter fun A : Finset (Fin 4) ↦
      A ∉ indepExample2 ∧ ∀ B : Finset (Fin 4), B ⊂ A → B ∈ indepExample2) =
      {{0, 3}, {1, 3}, {2, 3}, {0, 1, 2}} := by
    rw [indepExample2_def]; decide
  ext e
  rw [mem_edgeSet_complexHypergraph_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA_not, hA_min, rfl⟩
    have hA_mem : A ∈ ({({0, 3} : Finset (Fin 4)), {1, 3}, {2, 3}, {0, 1, 2}} :
        Finset (Finset (Fin 4))) := by
      rw [← hmin, Finset.mem_filter]; exact ⟨Finset.mem_univ A, hA_not, hA_min⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA_mem
    rcases hA_mem with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · have hmem : ({0, 3} : Finset (Fin 4)) ∈ Finset.univ.filter fun A : Finset (Fin 4) ↦
          A ∉ indepExample2 ∧ ∀ B : Finset (Fin 4), B ⊂ A → B ∈ indepExample2 := by
        rw [hmin]; simp
      obtain ⟨_, hnot, hsub⟩ := Finset.mem_filter.mp hmem
      exact ⟨{0, 3}, hnot, hsub, by simp⟩
    · have hmem : ({1, 3} : Finset (Fin 4)) ∈ Finset.univ.filter fun A : Finset (Fin 4) ↦
          A ∉ indepExample2 ∧ ∀ B : Finset (Fin 4), B ⊂ A → B ∈ indepExample2 := by
        rw [hmin]; simp
      obtain ⟨_, hnot, hsub⟩ := Finset.mem_filter.mp hmem
      exact ⟨{1, 3}, hnot, hsub, by simp⟩
    · have hmem : ({2, 3} : Finset (Fin 4)) ∈ Finset.univ.filter fun A : Finset (Fin 4) ↦
          A ∉ indepExample2 ∧ ∀ B : Finset (Fin 4), B ⊂ A → B ∈ indepExample2 := by
        rw [hmin]; simp
      obtain ⟨_, hnot, hsub⟩ := Finset.mem_filter.mp hmem
      exact ⟨{2, 3}, hnot, hsub, by simp⟩
    · have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ Finset.univ.filter fun A : Finset (Fin 4) ↦
          A ∉ indepExample2 ∧ ∀ B : Finset (Fin 4), B ⊂ A → B ∈ indepExample2 := by
        rw [hmin]; simp
      obtain ⟨_, hnot, hsub⟩ := Finset.mem_filter.mp hmem
      exact ⟨{0, 1, 2}, hnot, hsub, by simp⟩

/-- For every independence system `𝒜`, `subsetSeries S 𝒜` equals
`markedIndepSeries S (complexHypergraph 𝒜)`. -/
theorem subsetSeries_eq_markedIndepSeries_complexHypergraph {n : ℕ} (S : Finset (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜) :
    subsetSeries S 𝒜 = markedIndepSeries S (complexHypergraph 𝒜) := by
  rw [markedIndepSeries_eq_subsetSeries, indepFinset_complexHypergraph h𝒜]

/-- For any independence system `𝒜` on `Fin n`, special subset `S`, integer `q`, and multiplicity
tuple `m`, the `x^m` coefficient of `I_S(𝒜, x)^q` equals the marked chromatic polynomial
`{}_{m}Π^{mark}_{𝒢_𝒜}(q)`. -/
theorem coeff_subsetSeriesPow_eq_eval_markedChromaticPoly {n : ℕ} (S : Finset (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsIndepSystem 𝒜) (q : ℤ) (m : Fin n → ℕ) :
    MvPowerSeries.coeff (monomDeg m) (subsetSeriesPow S 𝒜 q) =
      (markedChromaticPoly S (complexHypergraph 𝒜) m).eval (q : ℚ) := by
  rw [subsetSeriesPow_def, subsetSeries_eq_markedIndepSeries_complexHypergraph S h𝒜]
  exact coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly S
    (complexHypergraph_hasNonemptyEdges h𝒜) q m

end IndependenceSystems

/-! ### 2. Non-Negativity for Simple Graphs (§6, Corollary 3 `graphnonnegative`) -/

section GraphNonnegativity

private lemma binomialPow_int_eq_rat {σ : Type*} (q : ℤ) {f : MvPowerSeries σ ℚ}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.binomialPow q f = MvPowerSeries.binomialPow (q : ℚ) f := by
  rw [MvPowerSeries.binomialPow_eq_formalBinom q hf,
    MvPowerSeries.binomialPow_eq_formalBinom_self (q : ℚ) hf]
  rfl

/-- Every 2-element edge `e ⊆ Fin n` defines a hyperplane (`codim = 1`) in `ℝ^n`. -/
theorem finrank_quot_hypergraphArrMat_of_card_two {n : ℕ} {e : Finset (Fin n)}
    (he : e.card = 2) :
    finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (hypergraphArrMat e).2) = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a - LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) b
  have hker : LinearMap.ker φ =
      intMatrixSubspace ℝ (hypergraphArrMat ({a, b} : Finset (Fin n))).2 := by
    ext v
    rw [LinearMap.mem_ker, mem_intMatrixSubspace_hypergraphArrMat_iff (K := ℝ)
      (by rw [Finset.card_pair hab])]
    simp only [LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero, Finset.mem_insert,
      Finset.mem_singleton, φ]
    constructor
    · intro hv x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact hv
      · exact hv.symm
      · rfl
    · intro hv
      exact hv a (Or.inl rfl) b (Or.inr rfl)
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨Pi.single a c, by simp [φ, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]⟩
  rw [← hker, (LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]

/-- Identification of the marked chromatic polynomial of a simple graph `G` with that of its
graphical hyperplane arrangement `M_G`. -/
theorem markedArrChromaticPoly_hypergraphOfGraph_eq {p n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (eIdx : Fin p ≃ {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(hypergraphOfGraph G)})
    (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedArrChromaticPoly (fun s ↦ hypergraphArrMat (eIdx s).1) S m =
      markedChromaticPoly S (hypergraphOfGraph G) m := by
  have hsimp := isSimpleHypergraph_hypergraphOfGraph G
  refine markedArrChromaticPoly_hypergraphArr_eq_of_forall_prime_eval_eq hsimp eIdx S m (N₀ := 0)
    fun q _ _ ↦ ?_
  exact (markedChromaticCount_eq_eval_markedChromaticPoly S hsimp.hasNonemptyEdges m q).symm

/-- **Section 6 Corollary 3 (`graphnonnegative`)**: for any simple graph `G` on `Fin n` and any
`q : ℤ` with `0 ≤ q`, the formal power series `I(G, -x)^{-q}` has all nonnegative coefficients. -/
theorem seriesNonneg_evalNegX_hypergraphOfGraph_neg_int {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {q : ℤ} (hq : 0 ≤ q) :
    SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-q : ℤ)
      (markedIndepSeries ∅ (hypergraphOfGraph G) - 1))) := by
  classical
  have hsimp := isSimpleHypergraph_hypergraphOfGraph G
  have hne := hsimp.hasNonemptyEdges
  let EFin := {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(hypergraphOfGraph G)}
  let eIdx : Fin (Fintype.card EFin) ≃ EFin := (Fintype.equivFin EFin).symm
  have hhyp : ∀ s : Fin (Fintype.card EFin),
      intMatrixSubspace ℝ (hypergraphArrMat (eIdx s).1).2 = ⊤ ∨
        finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (hypergraphArrMat (eIdx s).1).2) = 1 := by
    intro s
    right
    obtain ⟨u, v, huv, heq⟩ := mem_edgeSet_hypergraphOfGraph_iff.mp (eIdx s).2
    have hcard : (eIdx s).1.card = 2 := by
      have hset : (eIdx s).1 = ({u, v} : Finset (Fin n)) := by
        ext x
        have hx := Set.ext_iff.mp heq x
        simpa using hx
      rw [hset, Finset.card_pair huv.ne]
    exact finrank_quot_hypergraphArrMat_of_card_two hcard
  have hc : MvPowerSeries.constantCoeff (markedIndepSeries ∅ (hypergraphOfGraph G) - 1) = 0 := by
    simp [constantCoeff_markedIndepSeries ∅ hne]
  rw [seriesNonneg_iff]
  intro d
  let m : Fin n → ℕ := fun i ↦ d i
  have hd : monomDeg m = d := monomDeg_fun_apply d
  rw [binomialPow_int_eq_rat (-q) hc, ← hd,
    coeff_evalNegX_markedIndepSeries_pow ∅ hne (-q) m,
    ← markedArrChromaticPoly_hypergraphOfGraph_eq G eIdx ∅ m]
  simpa using sign_eval_neg_markedArrChromaticPoly_nonneg_of_hyperplane hhyp m hq

/-- Natural-number specialization of Section 6 Corollary 3 (`graphnonnegative`). -/
theorem seriesNonneg_evalNegX_hypergraphOfGraph_neg_nat {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (q : ℕ) :
    SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-(q : ℤ))
      (markedIndepSeries ∅ (hypergraphOfGraph G) - 1))) :=
  seriesNonneg_evalNegX_hypergraphOfGraph_neg_int G (Int.natCast_nonneg q)

end GraphNonnegativity

/-! ### 3. Section 7 Observation and Even Hypergraph Proposition -/

section EvenHypergraphSection

theorem seriesNonneg_one {σ : Type*} : SeriesNonneg (1 : MvPowerSeries σ ℚ) := by
  classical
  rw [seriesNonneg_iff]
  intro d
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> norm_num

theorem seriesNonneg_mul {σ : Type*} {f g : MvPowerSeries σ ℚ}
    (hf : SeriesNonneg f) (hg : SeriesNonneg g) : SeriesNonneg (f * g) := by
  classical
  rw [seriesNonneg_iff] at hf hg ⊢
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

theorem seriesNonneg_pow {σ : Type*} {f : MvPowerSeries σ ℚ}
    (hf : SeriesNonneg f) (k : ℕ) : SeriesNonneg (f ^ k) := by
  induction k with
  | zero => simpa using seriesNonneg_one
  | succ k ih => rw [pow_succ]; exact seriesNonneg_mul ih hf

private lemma evalNegX_pow {n : ℕ} (f : MvPowerSeries (Fin n) ℚ) (k : ℕ) :
    evalNegX (f ^ k) = (evalNegX f) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, evalNegX_mul, ih, pow_succ]

private lemma binomialPow_neg_nat_eq_pow {σ : Type*} {f : MvPowerSeries σ ℚ}
    (hf : MvPowerSeries.constantCoeff f = 0) (q : ℕ) :
    MvPowerSeries.binomialPow (-(q : ℤ)) f = (MvPowerSeries.binomialPow (-1 : ℤ) f) ^ q := by
  induction q with
  | zero =>
    simp [MvPowerSeries.binomialPow_zero_left hf]
  | succ q ih =>
    have hneg : -((q + 1 : ℕ) : ℤ) = -(q : ℤ) + (-1 : ℤ) := by omega
    rw [hneg, MvPowerSeries.binomialPow_add (-(q : ℤ)) (-1 : ℤ) hf, ih, pow_succ]

/-- **Section 7 Observation**: for any hypergraph `H` with nonempty edges, `I(H, -x)^{-q} ≥ 0`
for all `q ≥ 1` if and only if `I(H, -x)^{-1} ≥ 0`. -/
theorem seriesNonneg_evalNegX_forall_neg_nat_iff {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : H.HasNonemptyEdges) :
    (∀ q : ℕ, 1 ≤ q → SeriesNonneg (evalNegX
        (MvPowerSeries.binomialPow (-(q : ℤ)) (markedIndepSeries ∅ H - 1)))) ↔
      SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ) (markedIndepSeries ∅ H - 1))) := by
  constructor
  · intro h
    simpa using h 1 le_rfl
  · intro h1 q _
    have hc : MvPowerSeries.constantCoeff (markedIndepSeries ∅ H - 1) = 0 := by
      simp [constantCoeff_markedIndepSeries ∅ hH]
    rw [binomialPow_neg_nat_eq_pow hc q, evalNegX_pow]
    exact seriesNonneg_pow h1 q

private noncomputable def restrictSubst {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e) :
    Fin n → MvPowerSeries (Fin r) ℚ :=
  fun i ↦ if h : i ∈ e then MvPowerSeries.X (eFin.symm ⟨i, h⟩) else 0

private lemma hasSubst_restrictSubst {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e) :
    MvPowerSeries.HasSubst (restrictSubst eFin) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    dsimp only [restrictSubst]
    split_ifs <;> simp

private noncomputable def liftDeg {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (d : Fin r →₀ ℕ) : Fin n →₀ ℕ :=
  d.mapDomain fun j ↦ (eFin j).1

private lemma liftDeg_eq_zero_iff {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (d : Fin r →₀ ℕ) : liftDeg eFin d = 0 ↔ d = 0 := by
  have hinj : Function.Injective fun j : Fin r ↦ (eFin j).1 := fun _ _ h ↦
    eFin.injective (Subtype.ext h)
  constructor
  · intro h
    have h0 : liftDeg eFin d = liftDeg eFin 0 := by simpa [liftDeg] using h
    exact Finsupp.mapDomain_injective hinj h0
  · rintro rfl
    simp [liftDeg]

private lemma liftDeg_apply_of_mem {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (d : Fin r →₀ ℕ) {i : Fin n} (hi : i ∈ e) :
    liftDeg eFin d i = d (eFin.symm ⟨i, hi⟩) := by
  have hinj : Function.Injective fun j : Fin r ↦ (eFin j).1 := fun _ _ h ↦
    eFin.injective (Subtype.ext h)
  have heq : (eFin (eFin.symm ⟨i, hi⟩)).1 = i := by simp
  dsimp only [liftDeg]
  conv_lhs => rw [← heq]
  exact Finsupp.mapDomain_apply_of_injective hinj d (eFin.symm ⟨i, hi⟩)

private lemma liftDeg_apply_of_notMem {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (d : Fin r →₀ ℕ) {i : Fin n} (hi : i ∉ e) :
    liftDeg eFin d i = 0 := by
  refine Finsupp.mapDomain_of_notMem_range d i ?_
  rintro ⟨j, rfl⟩
  exact hi (eFin j).2

private lemma degree_liftDeg {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (d : Fin r →₀ ℕ) : (liftDeg eFin d).degree = d.degree := by
  dsimp only [Finsupp.degree, liftDeg]
  exact Finsupp.sum_mapDomain_index (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma prod_restrictSubst_liftDeg {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (d' : Fin r →₀ ℕ) :
    ((liftDeg eFin d').prod fun i k ↦ (restrictSubst eFin i) ^ k) =
      MvPowerSeries.monomial d' (1 : ℚ) := by
  rw [liftDeg, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    MvPowerSeries.monomial_one_eq]
  refine Finsupp.prod_congr fun j _ ↦ ?_
  have hj : (eFin j).1 ∈ e := (eFin j).2
  simp [restrictSubst, hj]

private lemma coeff_subst_restrictSubst {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (f : MvPowerSeries (Fin n) ℚ) (d' : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d' (MvPowerSeries.subst (restrictSubst eFin) f) =
      MvPowerSeries.coeff (liftDeg eFin d') f := by
  classical
  rw [MvPowerSeries.coeff_subst (hasSubst_restrictSubst eFin) f d']
  rw [finsum_eq_single _ (liftDeg eFin d')]
  · rw [prod_restrictSubst_liftDeg, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd_ne
    by_cases hsub : ∀ i ∈ d.support, i ∈ e
    · let d'' : Fin r →₀ ℕ := monomDeg fun j ↦ d (eFin j).1
      have hd_eq : d = liftDeg eFin d'' := by
        ext i
        by_cases hi : i ∈ e
        · rw [liftDeg_apply_of_mem eFin d'' hi]
          simp [d'']
        · rw [liftDeg_apply_of_notMem eFin d'' hi]
          by_contra hnz
          exact hi (hsub i (Finsupp.mem_support_iff.mpr hnz))
      have hne' : d'' ≠ d' := fun h ↦ hd_ne (hd_eq.trans (congrArg (liftDeg eFin) h))
      rw [hd_eq, prod_restrictSubst_liftDeg, MvPowerSeries.coeff_monomial_ne hne'.symm, smul_zero]
    · push Not at hsub
      obtain ⟨i, hi_supp, hi_not⟩ := hsub
      have hprod0 : (d.prod fun j k ↦ (restrictSubst eFin j) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hi_supp ?_
        have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi_supp
        simp [restrictSubst, hi_not, zero_pow hdi]
      rw [hprod0, map_zero, smul_zero]

private lemma subst_restrictSubst_one {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e) :
    MvPowerSeries.subst (restrictSubst eFin) (1 : MvPowerSeries (Fin n) ℚ) = 1 := by
  classical
  ext d'
  rw [coeff_subst_restrictSubst, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  exact if_congr (liftDeg_eq_zero_iff eFin d') rfl rfl

private lemma seriesNonneg_subst_restrictSubst {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    {f : MvPowerSeries (Fin n) ℚ} (hf : SeriesNonneg f) :
    SeriesNonneg (MvPowerSeries.subst (restrictSubst eFin) f) := by
  rw [seriesNonneg_iff] at hf ⊢
  intro d'
  rw [coeff_subst_restrictSubst]
  exact hf (liftDeg eFin d')

private lemma subst_restrictSubst_evalNegX {n r : ℕ} {e : Finset (Fin n)} (eFin : Fin r ≃ e)
    (f : MvPowerSeries (Fin n) ℚ) :
    MvPowerSeries.subst (restrictSubst eFin) (evalNegX f) =
      evalNegX (MvPowerSeries.subst (restrictSubst eFin) f) := by
  ext d'
  rw [coeff_subst_restrictSubst, coeff_evalNegX, coeff_evalNegX, coeff_subst_restrictSubst,
    degree_liftDeg]

private lemma subst_restrictSubst_markedIndepSeries {n r : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) {e : Finset (Fin n)} (he : (e : Set (Fin n)) ∈ E(H))
    (eFin : Fin r ≃ e) :
    MvPowerSeries.subst (restrictSubst eFin) (markedIndepSeries ∅ H) =
      markedIndepSeries ∅ (singleEdgeHypergraph r) := by
  classical
  ext d'
  rw [coeff_subst_restrictSubst, coeff_markedIndepSeries, coeff_markedIndepSeries]
  refine if_congr ?_ rfl rfl
  rw [isMarkedIndep_iff, isMarkedIndep_iff]
  refine and_congr ?_ ?_
  · rw [isIndepSet_iff, isIndepSet_iff]
    simp only [toFinset_multisetOfTuple, mem_edgeSet_singleEdgeHypergraph_iff, forall_eq]
    constructor
    · intro hind hsub
      apply hind (e : Set (Fin n)) he
      intro i hi
      have hmem : eFin.symm ⟨i, hi⟩ ∈ (supp fun j : Fin r ↦ d' j) :=
        Finset.mem_coe.mp (hsub (Set.mem_univ _))
      rw [Finset.mem_coe, mem_supp_iff, liftDeg_apply_of_mem eFin d' hi]
      exact mem_supp_iff.mp hmem
    · intro hnot e' he' hsub
      have he'_sub : e' ⊆ (e : Set (Fin n)) := fun i hi ↦ by
        have hnz : liftDeg eFin d' i ≠ 0 := mem_supp_iff.mp (Finset.mem_coe.mp (hsub hi))
        by_contra hnot_e
        exact hnz (liftDeg_apply_of_notMem eFin d' hnot_e)
      have he'_eq : e' = (e : Set (Fin n)) :=
        (isSimpleHypergraph_iff.mp hH).2.2 e' he' (e : Set (Fin n)) he he'_sub
      subst he'_eq
      apply hnot
      intro j _
      have hj : (eFin j).1 ∈ (supp fun i : Fin n ↦ liftDeg eFin d' i) :=
        Finset.mem_coe.mp (hsub (eFin j).2)
      rw [mem_supp_iff, liftDeg_apply_of_mem eFin d' (eFin j).2] at hj
      simpa [Finset.mem_coe, mem_supp_iff] using hj
  · simp only [Finset.notMem_empty, not_false_eq_true, count_multisetOfTuple, forall_true_left]
    constructor
    · intro h j
      have hj := h (eFin j).1
      rw [liftDeg_apply_of_mem eFin d' (eFin j).2] at hj
      simpa using hj
    · intro h i
      by_cases hi : i ∈ e
      · rw [liftDeg_apply_of_mem eFin d' hi]
        exact h (eFin.symm ⟨i, hi⟩)
      · rw [liftDeg_apply_of_notMem eFin d' hi]
        exact Nat.zero_le 1

/-- **Section 7 Proposition**: if `H` is a simple hypergraph on `Fin n` such that
`I(H, -x)^{-1}` has all nonnegative coefficients, then every edge of `H` has even cardinality. -/
theorem isEvenHypergraph_of_seriesNonneg_evalNegX_neg_one {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H)
    (hnonneg : SeriesNonneg (evalNegX
      (MvPowerSeries.binomialPow (-1 : ℤ) (markedIndepSeries ∅ H - 1)))) :
    IsEvenHypergraph H := by
  classical
  rw [isEvenHypergraph_iff]
  intro e_set he_set
  by_contra hnot_even
  have heFin : e_set.Finite := Set.toFinite e_set
  let e : Finset (Fin n) := heFin.toFinset
  have he_coe : (e : Set (Fin n)) = e_set := Set.Finite.coe_toFinset heFin
  have he_mem : (e : Set (Fin n)) ∈ E(H) := he_coe.symm ▸ he_set
  have h2 : 2 ≤ e.card := by
    have h2' := (isSimpleHypergraph_iff.mp hH).2.1 e_set he_set
    rwa [← he_coe, Set.ncard_coe_finset] at h2'
  have hodd : Odd e.card := by
    rw [← Nat.not_even_iff_odd]
    rwa [← he_coe, Set.ncard_coe_finset] at hnot_even
  have h3 : 3 ≤ e.card := by
    rcases hodd with ⟨k, hk⟩
    omega
  let r : ℕ := e.card
  let eFin : Fin r ≃ e := (Fintype.equivFinOfCardEq (Fintype.card_coe e)).symm
  have hrest_nonneg : SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
      (markedIndepSeries ∅ (singleEdgeHypergraph r) - 1))) := by
    have h1 := seriesNonneg_subst_restrictSubst eFin hnonneg
    rw [subst_restrictSubst_evalNegX] at h1
    have hc : MvPowerSeries.constantCoeff (markedIndepSeries ∅ H - 1) = 0 := by
      simp [constantCoeff_markedIndepSeries ∅ hH.hasNonemptyEdges]
    rw [MvPowerSeries.subst_binomialPow (hasSubst_restrictSubst eFin) (-1 : ℤ)
      (by simp [hc]), MvPowerSeries.subst_sub (hasSubst_restrictSubst eFin),
      subst_restrictSubst_one eFin,
      subst_restrictSubst_markedIndepSeries hH he_mem eFin] at h1
    exact h1
  have hr1 : 1 ≤ r := by omega
  have hcoeff_nonneg : (0 : ℚ) ≤ MvPowerSeries.coeff (monomDeg fun _ : Fin r ↦ 2)
      (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
        (markedIndepSeries ∅ (singleEdgeHypergraph r) - 1))) :=
    (seriesNonneg_iff.mp hrest_nonneg) _
  have hc_single : MvPowerSeries.constantCoeff
      (markedIndepSeries ∅ (singleEdgeHypergraph r) - 1) = 0 := by
    simp [constantCoeff_markedIndepSeries ∅ (hasNonemptyEdges_singleEdgeHypergraph hr1)]
  rw [binomialPow_int_eq_rat (-1) hc_single,
    coeff_evalNegX_markedIndepSeries_pow ∅ (hasNonemptyEdges_singleEdgeHypergraph hr1) (-1) _,
    Int.cast_neg, Int.cast_one,
    eval_neg_one_markedChromaticPoly_singleEdgeHypergraph_two hr1] at hcoeff_nonneg
  have hwt : weight (fun _ : Fin r ↦ 2) = 2 * r := by
    simp [weight_def, mul_comm]
  rw [hwt, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, one_mul] at hcoeff_nonneg
  have hneg2 : (-2 : ℚ) ^ r = -((2 : ℚ) ^ r) := by
    rw [show (-2 : ℚ) = -(2 : ℚ) by norm_num, hodd.neg_pow]
  have hpow_ge : (8 : ℚ) ≤ (2 : ℚ) ^ r := by
    calc
      (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (2 : ℚ) ^ r := pow_le_pow_right₀ (by norm_num) h3
  rw [hneg2] at hcoeff_nonneg
  linarith

end EvenHypergraphSection

/-! ### 4. Non-Vacuity and Sharpness Witnesses (§6–§7) -/

section NonVacuityAndWitnesses

/-- Every simple graph yields an even hypergraph (`|e| = 2` for every edge). -/
theorem isEvenHypergraph_hypergraphOfGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : IsEvenHypergraph (hypergraphOfGraph G) := by
  rw [isEvenHypergraph_iff]
  intro e he
  obtain ⟨u, v, huv, rfl⟩ := mem_edgeSet_hypergraphOfGraph_iff.mp he
  rw [Set.ncard_pair huv.ne]
  exact even_two

/-- Non-vacuity witness for Corollary 3 (`graphnonnegative`) and the Section 7 Proposition:
the complete graph `K_3` gives a non-degenerate simple even hypergraph with
`I(K_3, -x)^{-1} ≥ 0`. -/
theorem nonvacuity_completeGraph_three :
    let H := hypergraphOfGraph (SimpleGraph.completeGraph (Fin 3))
    IsSimpleHypergraph H ∧ E(H).Nonempty ∧ IsEvenHypergraph H ∧
      SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ) (markedIndepSeries ∅ H - 1))) := by
  refine ⟨isSimpleHypergraph_hypergraphOfGraph _, ?_, isEvenHypergraph_hypergraphOfGraph _,
    seriesNonneg_evalNegX_hypergraphOfGraph_neg_nat _ 1⟩
  exact ⟨{0, 1}, mem_edgeSet_hypergraphOfGraph_iff.mpr ⟨0, 1, by decide, rfl⟩⟩

/-- Non-vacuity and sharpness witness for the Section 7 Proposition: the 3-vertex single-edge
hypergraph is simple, non-even, and satisfies `¬ SeriesNonneg (I(H, -x)^{-1})`. -/
theorem witness_singleEdgeHypergraph_three_not_seriesNonneg :
    IsSimpleHypergraph (singleEdgeHypergraph 3) ∧
      ¬ IsEvenHypergraph (singleEdgeHypergraph 3) ∧
      ¬ SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
          (markedIndepSeries ∅ (singleEdgeHypergraph 3) - 1))) := by
  have hsimp : IsSimpleHypergraph (singleEdgeHypergraph 3) :=
    isSimpleHypergraph_singleEdgeHypergraph (by decide)
  have hnot_even : ¬ IsEvenHypergraph (singleEdgeHypergraph 3) := by
    intro heven
    have h3 : Even (Set.univ : Set (Fin 3)).ncard :=
      (isEvenHypergraph_iff.mp heven) Set.univ (mem_edgeSet_singleEdgeHypergraph_iff.mpr rfl)
    simp only [Set.ncard_univ, Nat.card_fin] at h3
    rcases h3 with ⟨k, hk⟩
    omega
  exact ⟨hsimp, hnot_even, fun hnonneg ↦
    hnot_even (isEvenHypergraph_of_seriesNonneg_evalNegX_neg_one hsimp hnonneg)⟩

end NonVacuityAndWitnesses

/-! ### 5. Polynomial Identity Bridge for Read's Cycle Formula (§4) -/

section CycleBridge

/-- **Read's Cycle Formula (polynomial identity in `ℚ[X]`)**: for every `3 ≤ n` and multiplicity
tuple `m : Fin n → ℕ`, the unmarked marked chromatic polynomial of the cycle graph `C_n` equals
`readCyclePoly hn m`. -/
theorem markedChromaticPoly_cycleGraph_eq_readCyclePoly {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) :
    markedChromaticPoly ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph n)) m =
      readCyclePoly hn m := by
  let M : ℕ := 2 * Finset.univ.sup m
  let s : Set ℚ := Set.range fun t : ℕ ↦ ((M + t : ℕ) : ℚ)
  have hs_inf : s.Infinite := Set.infinite_range_of_injective fun a b hab ↦ by
    have hab' := Nat.cast_injective (R := ℚ) hab
    omega
  refine polynomial_rat_eq_of_infinite_eval_eq hs_inf ?_
  rintro _ ⟨t, rfl⟩
  have hq : ∀ r : Fin n, m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ≤ M + t := by
    intro r
    have h1 : m r ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ r)
    have h2 : m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ≤ Finset.univ.sup m :=
      Finset.le_sup (Finset.mem_univ _)
    omega
  rw [← markedChromaticCount_eq_eval_markedChromaticPoly ∅
    (isSimpleHypergraph_hypergraphOfGraph (SimpleGraph.cycleGraph n)).hasNonemptyEdges m (M + t)]
  exact markedChromaticCount_cycleGraph_eq_eval_readCyclePoly hn m (M + t) hq

end CycleBridge

end Papers.arxiv_2507_20847
