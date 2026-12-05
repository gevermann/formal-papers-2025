module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Donoho-Elad
   Spark Uncertainty Principle", arXiv:2509.00001, https://arxiv.org/abs/2509.00001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FrameSpark
public import PaperLib.Analysis.Approximation.SparseRecovery.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame

/-!
# Discrete Frame Spark and Donoho--Elad Background

Formalization of Section 1 (`Introduction`) of K. Mahesh Krishna, *Continuous Donoho-Elad Spark
Uncertainty Principle* (`arXiv:2509.00001`, `CONTINUOUS_SPARK.tex`, lines 97–162), stated on the
canonical `PaperLib` and `TauCeti` finite-frame carriers (`FiniteFrame.IsFrame`,
`FiniteFrame.IsNormalized`, `FiniteFrame.frameSpark`, `TauCeti.analysisMap`,
`TauCeti.synthesisMap`, `NormedSpace.l0Encard`):

* `Papers.arxiv_2509_00001.discrete_isFrame_iff_span_range_eq_top`: Han--Kornelson span
  characterization of finite frames in finite-dimensional Hilbert spaces.
* `Papers.arxiv_2509_00001.discrete_normalization_preserves_frame`: normalizing any finite
  frame of nonzero vectors preserves the frame property, guarantees spark at least `2`, and
  yields a surjective synthesis operator in finite dimension.
* `Papers.arxiv_2509_00001.discrete_synthesis_adjoint_and_surjective`: the synthesis map is the
  adjoint of the analysis map and is surjective for any finite frame in finite dimension.
* `Papers.arxiv_2509_00001.discrete_spark_eq_ker_synthesisMap`: equality of the
  dependent-subfamily definition and kernel `ℓ⁰`-infimum characterization of frame spark.
* `Papers.arxiv_2509_00001.donoho_elad_spark_uncertainty_principle`: Donoho--Elad Spark
  Uncertainty Principle (Theorem 1.3).
* `Papers.arxiv_2509_00001.donoho_elad_spark_sparsity_iff`,
  `Papers.arxiv_2509_00001.donoho_elad_spark_sparsity_iff_finRange`,
  `Papers.arxiv_2509_00001.donoho_elad_spark_sparsity_uniqueSolution`: Donoho--Elad Spark
  Sparsity Theorem parts (i) and (ii) (Theorem 1.4) and Problem 1.1.

## Main declarations

* `Papers.arxiv_2509_00001.discrete_isFrame_iff_span_range_eq_top`
* `Papers.arxiv_2509_00001.discrete_normalization_preserves_frame`
* `Papers.arxiv_2509_00001.discrete_synthesis_adjoint_and_surjective`
* `Papers.arxiv_2509_00001.discrete_spark_eq_ker_synthesisMap`
* `Papers.arxiv_2509_00001.donoho_elad_spark_uncertainty_principle`
* `Papers.arxiv_2509_00001.donoho_elad_spark_sparsity_iff`
* `Papers.arxiv_2509_00001.donoho_elad_spark_sparsity_iff_finRange`
* `Papers.arxiv_2509_00001.donoho_elad_spark_sparsity_uniqueSolution`

## Source correspondence

Corresponds to `CONTINUOUS_SPARK.tex` (Section 1, lines 97–162):
* Span equivalence and normalization (lines 98–102):
  `discrete_isFrame_iff_span_range_eq_top`, `discrete_normalization_preserves_frame`.
* Analysis/synthesis operators and surjectivity (lines 103–110, 128):
  `discrete_synthesis_adjoint_and_surjective`.
* Problem 1.1 (lines 112–125): `FiniteFrame.IsUniqueFrameL0Solution`.
* Definition 1.2 (lines 129–135): `discrete_spark_eq_ker_synthesisMap`.
* Theorem 1.3 (lines 137–142): `donoho_elad_spark_uncertainty_principle`.
* Theorem 1.4 (lines 144–161): `donoho_elad_spark_sparsity_iff`,
  `donoho_elad_spark_sparsity_iff_finRange`, `donoho_elad_spark_sparsity_uniqueSolution`.
-/

public section

noncomputable section

open scoped ENNReal
open PaperLib.NormedSpace

namespace Papers.arxiv_2509_00001

section DiscreteFrames

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- In a finite-dimensional Hilbert space over `𝕜`, a finite family `τ : ι → E` is a frame if
and only if its range spans `E`. -/
theorem discrete_isFrame_iff_span_range_eq_top [FiniteDimensional 𝕜 E] (τ : ι → E) :
    FiniteFrame.IsFrame 𝕜 τ ↔ Submodule.span 𝕜 (Set.range τ) = ⊤ :=
  FiniteFrame.isFrame_iff_span_range_eq_top_of_finiteDimensional τ

/-- Unit normalization of a finite frame of nonzero vectors yields a normalized finite frame
with spark at least `2` and surjective synthesis operator in finite dimension. -/
theorem discrete_normalization_preserves_frame [FiniteDimensional 𝕜 E] {τ : ι → E}
    (hτ : FiniteFrame.IsFrame 𝕜 τ) (hnz : ∀ j : ι, τ j ≠ 0) :
    let τ' := FiniteFrame.normalizeFrame 𝕜 τ
    FiniteFrame.IsNormalized τ' ∧ FiniteFrame.IsFrame 𝕜 τ' ∧
      2 ≤ FiniteFrame.frameSpark 𝕜 τ' ∧ Function.Surjective (TauCeti.synthesisMap 𝕜 τ') := by
  have hnorm : FiniteFrame.IsNormalized (FiniteFrame.normalizeFrame 𝕜 τ) :=
    FiniteFrame.isNormalized_normalizeFrame hnz
  have hframe : FiniteFrame.IsFrame 𝕜 (FiniteFrame.normalizeFrame 𝕜 τ) :=
    FiniteFrame.isFrame_normalizeFrame hτ hnz
  exact ⟨hnorm, hframe, hnorm.two_le_frameSpark, hframe.surjective_synthesisMap⟩

/-- In finite dimension, the synthesis map `TauCeti.synthesisMap 𝕜 τ` is the adjoint of the
analysis map `TauCeti.analysisMap 𝕜 τ`, and for any finite frame `τ` every target vector
`h : E` admits at least one feasible representation `TauCeti.synthesisMap 𝕜 τ d = h`. -/
theorem discrete_synthesis_adjoint_and_surjective [FiniteDimensional 𝕜 E] {τ : ι → E}
    (hτ : FiniteFrame.IsFrame 𝕜 τ) :
    LinearMap.adjoint (TauCeti.analysisMap 𝕜 τ) = TauCeti.synthesisMap 𝕜 τ ∧
      ∀ h : E, ∃ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = h :=
  ⟨TauCeti.adjoint_analysisMap τ, hτ.surjective_synthesisMap⟩

/-- Characterization of `FiniteFrame.frameSpark 𝕜 τ` both as the minimum cardinality of a
linearly dependent subfamily and as the minimum `ℓ⁰`-cardinality over nonzero vectors in
`ker (TauCeti.synthesisMap 𝕜 τ)`. -/
theorem discrete_spark_eq_ker_synthesisMap (τ : ι → E) :
    FiniteFrame.frameSpark 𝕜 τ =
      (⨅ (M : Finset ι) (_ : ¬ LinearIndependent 𝕜 (fun j : M ↦ τ j.1)), (M.card : ℕ∞)) ∧
    FiniteFrame.frameSpark 𝕜 τ =
      ⨅ (d : EuclideanSpace 𝕜 ι) (_ : d ≠ 0) (_ : TauCeti.synthesisMap 𝕜 τ d = 0),
        l0Encard (d : ι → 𝕜) :=
  ⟨FiniteFrame.frameSpark_def 𝕜 τ, FiniteFrame.frameSpark_eq_iInf_ker_synthesisMap τ⟩

/-- **Donoho--Elad Spark Uncertainty Principle**: for any distinct coefficient vectors
`a, b : EuclideanSpace 𝕜 ι` satisfying `TauCeti.synthesisMap 𝕜 τ a = TauCeti.synthesisMap 𝕜 τ b`,
`FiniteFrame.frameSpark 𝕜 τ ≤ l0Encard a + l0Encard b`. -/
theorem donoho_elad_spark_uncertainty_principle (τ : ι → E) {a b : EuclideanSpace 𝕜 ι}
    (hne : a ≠ b) (hab : TauCeti.synthesisMap 𝕜 τ a = TauCeti.synthesisMap 𝕜 τ b) :
    FiniteFrame.frameSpark 𝕜 τ ≤ l0Encard (a : ι → 𝕜) + l0Encard (b : ι → 𝕜) :=
  FiniteFrame.frameSpark_le_l0Encard_add τ hne hab

/-- **Donoho--Elad Spark Sparsity Theorem (part i, general `k : ℕ`)**: for every `k : ℕ`, there
is at most one coefficient vector `c` with `TauCeti.synthesisMap 𝕜 τ c = h` and
`l0Encard c ≤ k` for every `h : E` if and only if `2 * k < FiniteFrame.frameSpark 𝕜 τ`. -/
theorem donoho_elad_spark_sparsity_iff (τ : ι → E) (k : ℕ) :
    (∀ h : E, ∀ c d : EuclideanSpace 𝕜 ι,
      TauCeti.synthesisMap 𝕜 τ c = h → l0Encard (c : ι → 𝕜) ≤ k →
      TauCeti.synthesisMap 𝕜 τ d = h → l0Encard (d : ι → 𝕜) ≤ k → c = d) ↔
      ((2 * k : ℕ) : ℕ∞) < FiniteFrame.frameSpark 𝕜 τ :=
  FiniteFrame.exists_atmost_one_l0Encard_le_iff_lt_frameSpark τ k

/-- **Donoho--Elad Spark Sparsity Theorem (part i, range `1 ≤ k ≤ n`)**: for every
`1 ≤ k ≤ Fintype.card ι`, uniqueness of `k`-sparse synthesis representations holds for every
`h : E` if and only if `2 * k < FiniteFrame.frameSpark 𝕜 τ`. -/
theorem donoho_elad_spark_sparsity_iff_finRange (τ : ι → E) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ((∀ h : E, ∀ c d : EuclideanSpace 𝕜 ι,
        TauCeti.synthesisMap 𝕜 τ c = h → l0Encard (c : ι → 𝕜) ≤ k →
        TauCeti.synthesisMap 𝕜 τ d = h → l0Encard (d : ι → 𝕜) ≤ k → c = d) ↔
        ((2 * k : ℕ) : ℕ∞) < FiniteFrame.frameSpark 𝕜 τ) :=
  fun k _ _ ↦ FiniteFrame.exists_atmost_one_l0Encard_le_iff_lt_frameSpark τ k

/-- **Donoho--Elad Spark Sparsity Theorem (part ii)**: if `TauCeti.synthesisMap 𝕜 τ c = h` and
`l0Encard c < (FiniteFrame.frameSpark 𝕜 τ : ℝ≥0∞) / 2`, then `c` is the unique discrete
`ℓ⁰`-solution to `TauCeti.synthesisMap 𝕜 τ d = h`. -/
theorem donoho_elad_spark_sparsity_uniqueSolution (τ : ι → E) {h : E}
    {c : EuclideanSpace 𝕜 ι} (hc_eq : TauCeti.synthesisMap 𝕜 τ c = h)
    (hc_lt : ((l0Encard (c : ι → 𝕜) : ℕ∞) : ℝ≥0∞) < (FiniteFrame.frameSpark 𝕜 τ : ℝ≥0∞) / 2) :
    FiniteFrame.IsUniqueFrameL0Solution 𝕜 τ h c :=
  FiniteFrame.isUniqueFrameL0Solution_of_l0Encard_lt_half τ hc_eq hc_lt

end DiscreteFrames

end Papers.arxiv_2509_00001
