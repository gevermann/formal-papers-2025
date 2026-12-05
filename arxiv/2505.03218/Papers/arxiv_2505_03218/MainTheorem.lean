

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Irina Shafkulovska, "A
   Characterization of Metaplectic Time-Frequency Representations", arXiv:2505.03218,
   https://arxiv.org/abs/2505.03218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03218.OperatorCovariance

import Papers.arxiv_2505_03218.ClosedSubgroupRigidity
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Characterization of Metaplectic Time-Frequency Representations

This module completes the formalization of Karlheinz Gröchenig and Irina Shafkulovska,
*A Characterization of Metaplectic Time-Frequency Representations*
(`meta_TF_covariance.tex`), combining closed-subgroup automatic
linearity (`Papers/arxiv-2505.03218/ClosedSubgroupRigidity.lean`) with operator covariance,
projective kernels, and the distributional Schur endgame
(`Papers/arxiv-2505.03218/OperatorCovariance.lean`):

1. **Operator-level automatic linearity and metaplectic classification**: any nonzero continuous
   linear operator `T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfying `IsOperatorCovariant T c Φ` with
   Lebesgue-null-measurable or Borel-measurable `Φ` has `projectiveKernel T = ⊥`, `c = 1`,
   invertible matrix distortion `Φ z = Matrix.toEuclideanLin A z`, and unique metaplectic
   representation `T F = a • (metaplecticSchwartz A F : 𝓢')` (`A ∈ Sp(κ, ℝ)`, `a ≠ 0`).
2. **Characterization of covariant bilinear time-frequency representations**: every nonzero
   separately weak*-continuous (topologically or sequentially) bilinear map
   `R : 𝓢(E_ι, ℂ) × 𝓢(E_ι, ℂ) → 𝓢'(E_{ι ⊕ ι}, ℂ)` satisfying `IsBilinearCovariant R c Φ_R` with
   measurable (or null-measurable) `Φ_R` has the form
   `R f g = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')` for unique `A ∈ Sp(ι ⊕ ι, ℝ)` and
   `a ≠ 0`, together with the full `↔` characterization.
3. **Structural corollaries**: `(a)` uniqueness of `(c, Φ_R)` (`c = 1`) and continuous
   `ℝ`-linearity of `Φ_R`; `(b)` jointly continuous lifting of `R` into `𝓢(E_{ι ⊕ ι}, ℂ)`;
   `(c)` non-degeneracy (`R f g = 0 ↔ f = 0 ∨ g = 0` and left/right faithfulness);
   `(d)` `L²` scaled isometry extension `‖R_{L²} u v‖ = ‖a‖ * ‖u‖ * ‖v‖`; and `(e)` dense linear
   span of `{ R f g }` in `𝓢(E_{ι ⊕ ι}, ℂ)`, `L²(E_{ι ⊕ ι}, ℂ)`, and `𝓢'(E_{ι ⊕ ι}, ℂ)`.
4. **Sesquilinear correspondence**: right-frequency sign flip `phaseSpaceSignFlipRight`,
   sesquilinear covariance `IsSesquilinearCovariant`, conjugation equivalences
   `bilinearToSesquilinear` and `sesquilinearToBilinear`, distortion transport
   `Φ_sesq = Φ_R ∘ phaseSpaceSignFlipRight ι`, and sesquilinear metaplectic classification.
5. **Classical cross-Wigner distribution and joint hypothesis verification**: construction of
   `crossWigner` on `𝓢(E_ι, ℂ)` via `shearWigner` and `partialFourierRight`, its pointwise integral
   formula, general and diagonal time-frequency shift covariance, and concrete intended-domain
   verification of all hypotheses of the main theorem for `crossWignerBilinear`.

## Main declarations

* Operator-level linearity & classification (`Papers.arxiv_2505_03218`):
  `exists_isUnit_matrix_of_isOperatorCovariant_of_nullMeasurable`,
  `exists_isUnit_matrix_of_isOperatorCovariant_of_measurable`,
  `existsUnique_metaplectic_of_isOperatorCovariant_of_nullMeasurable`,
  `existsUnique_metaplectic_of_isOperatorCovariant_of_measurable`.
* Main bilinear classification (`Papers.arxiv_2505_03218`):
  `existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable`,
  `exists_metaplectic_of_isBilinearCovariant_of_measurable`,
  `exists_metaplectic_of_seq_isBilinearCovariant_of_measurable`,
  `isBilinearCovariant_measurable_iff_exists_metaplectic`.
* Structural corollaries (`Papers.arxiv_2505_03218`): `cor_from_main_phi_unique_and_linear`,
  `cor_from_main_maps_into_schwartz`, `cor_from_main_nondegenerate`,
  `cor_from_main_lp2_isometry_extension`, `cor_from_main_dense_range`.
* Sesquilinear correspondence (`Papers.arxiv_2505_03218`): `phaseSpaceSignFlipRight`,
  `IsSesquilinearCovariant`, `bilinearToSesquilinear`, `sesquilinearToBilinear`,
  `isSesquilinearCovariant_bilinearToSesquilinear_iff`,
  `isBilinearCovariant_sesquilinearToBilinear_iff`,
  `existsUnique_metaplectic_of_isSesquilinearCovariant_of_nullMeasurable`,
  `exists_metaplectic_of_isSesquilinearCovariant_of_measurable`.
* Classical cross-Wigner distribution & witnesses (`Papers.arxiv_2505_03218`): `shearWigner`,
  `partialFourierRight`, `crossWigner`, `crossWigner_apply`, `crossWigner_symmTFShiftSchwartz`,
  `crossWigner_diag_tfShiftSchwartz`, `wignerDistortion`, `crossWignerBilinear`,
  `crossWignerBilinear_satisfies_main_theorem`, `sesquilinearCovariant_fin_one_witness`.

## Source correspondence

Corresponds to `meta_TF_covariance.tex`:

* Cross-Wigner definition `(1.1)` (lines 209–213): `shearWigner`, `partialFourierRight`,
  `crossWigner`, `crossWigner_apply`.
* `\label{eq:n4}` (lines 227–231): `crossWigner_diag_tfShiftSchwartz`.
* `\label{eq:n2}` (lines 245–254): `crossWigner_symmTFShiftSchwartz`.
* `\label{thm:main}` (lines 304–312, Sequential weak* setup lines 427–434, Proof lines 702–764):
  `exists_metaplectic_of_isBilinearCovariant_of_measurable`,
  `existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable`,
  `exists_metaplectic_of_seq_isBilinearCovariant_of_measurable`,
  `isBilinearCovariant_measurable_iff_exists_metaplectic`,
  `existsUnique_metaplectic_of_isOperatorCovariant_of_measurable`,
  `existsUnique_metaplectic_of_isOperatorCovariant_of_nullMeasurable`.
* `\label{cor:from_main}` (lines 319–334; line 331 writes `\lrd` as a typographical macro slip for
  `\lrdd = L^2(\mathbb{R}^{2d})`): `(a)` `cor_from_main_phi_unique_and_linear`;
  `(b)` `cor_from_main_maps_into_schwartz`; `(c)` `cor_from_main_nondegenerate`;
  `(d)` `cor_from_main_lp2_isometry_extension`; `(e)` `cor_from_main_dense_range`.
* Sesquilinear remark (lines 354–373): `phaseSpaceSignFlipRight`, `IsSesquilinearCovariant`,
  `bilinearToSesquilinear`, `sesquilinearToBilinear`,
  `isSesquilinearCovariant_bilinearToSesquilinear_iff`,
  `exists_metaplectic_of_isSesquilinearCovariant_of_measurable`.
* `\label{prop:Phi_linear}` (lines 652–697):
  `exists_isUnit_matrix_of_isOperatorCovariant_of_nullMeasurable`,
  `exists_isUnit_matrix_of_isOperatorCovariant_of_measurable`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Function LocallyConvex MeasureTheory Metaplectic Set
  Topology
open scoped BigOperators ENNReal FourierTransform InnerProductSpace Matrix NNReal SchwartzMap

namespace Papers.arxiv_2505_03218

section InternalHelpers

private lemma sumTensor_phaseSpaceMk {ι : Type*} [Fintype ι]
    (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) (u v : EuclideanSpace ℝ ι) :
    sumTensor f g (phaseSpaceMk u v) = f u * g v := by
  rw [sumTensor_apply]
  have h1 : (WithLp.toLp 2 fun i : ι ↦ phaseSpaceMk u v (.inl i)) = u :=
    by ext i; exact phaseSpaceMk_apply_inl u v i
  have h2 : (WithLp.toLp 2 fun j : ι ↦ phaseSpaceMk u v (.inr j)) = v :=
    by ext j; exact phaseSpaceMk_apply_inr u v j
  rw [h1, h2]

private lemma phaseSpaceMk_sub {ι : Type*} [Fintype ι] (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ ι) :
    phaseSpaceMk x₁ ω₁ - phaseSpaceMk x₂ ω₂ = phaseSpaceMk (x₁ - x₂) (ω₁ - ω₂) := by
  rw [sub_eq_add_neg, phaseSpaceMk_neg, phaseSpaceMk_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

private lemma inner_phaseSpaceMk {ι : Type*} [Fintype ι] (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ ι) :
    ⟪phaseSpaceMk x₁ ω₁, phaseSpaceMk x₂ ω₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪ω₁, ω₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, phaseSpaceMk_apply_inl,
    phaseSpaceMk_apply_inr]

private lemma conjSchwartz_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℂ) (g : 𝓢(E, ℂ)) : conjSchwartz (α • g) = starRingEnd ℂ α • conjSchwartz g := by
  ext t; simp only [conjSchwartz_apply, smul_apply, smul_eq_mul, map_mul]

private def lpTensorPostcomp {ι : Type*} [Fintype ι]
    (M : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) where
  toFun u :=
    { toFun := fun v ↦ M (lpTensor u v)
      map_add' := fun v₁ v₂ ↦ by rw [lpTensor_add_right, map_add]
      map_smul' := fun α v ↦ by rw [lpTensor_smul_right, map_smul]; rfl }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change M (lpTensor (u₁ + u₂) v) = M (lpTensor u₁ v) + M (lpTensor u₂ v)
    rw [lpTensor_add_left, map_add]
  map_smul' α u := LinearMap.ext fun v ↦ by
    change M (lpTensor (α • u) v) = α • M (lpTensor u v)
    rw [lpTensor_smul_left, map_smul]

private lemma lpTensorPostcomp_apply {ι : Type*} [Fintype ι]
    (M : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))))
    (u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    lpTensorPostcomp M u v = M (lpTensor u v) := rfl

private lemma dense_span_image_of_denseRange {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (L : X →L[ℂ] Y) (hL : DenseRange L) {s : Set X} {t : Set Y}
    (hs : Dense (Submodule.span ℂ s : Set X)) (hst : ∀ x ∈ s, L x ∈ t) :
    Dense (Submodule.span ℂ t : Set Y) := by
  refine (hL.dense_image L.continuous hs).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.span_induction (fun z hz ↦ Submodule.subset_span (hst z hz)) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun α u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ α hu) hx

end InternalHelpers

/-! ### Part 1: Automatic Linearity of `Φ` and Operator-Level Metaplectic Classification -/

section OperatorMainTheorem

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Automatic invertible linearity of covariant operator distortions (null-measurable form)**:
for any nonzero continuous linear operator `T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfying
`IsOperatorCovariant T c Φ` with `NullMeasurable Φ volume`, `projectiveKernel T = ⊥`, `c = 1`, and
there exists an invertible real matrix `A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ` (`IsUnit A`) such that
`Φ z = Matrix.toEuclideanLin A z` for all `z`. -/
theorem exists_isUnit_matrix_of_isOperatorCovariant_of_nullMeasurable
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hΦ : NullMeasurable Φ volume) :
    projectiveKernel T = ⊥ ∧ c = 1 ∧
      ∃ A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ, IsUnit A ∧
        ∀ z : EuclideanSpace ℝ (κ ⊕ κ), Φ z = Matrix.toEuclideanLin A z := by
  obtain ⟨hbot, A, hA_unit, hΦA⟩ := eq_bot_and_exists_isUnit_matrix_of_nullMeasurable
    (isClosed_projectiveKernel T) hΦ (phi_add_sub_mem_projectiveKernel hT hTcov)
    (injective_quotient_comp_phi hT hTcov)
  obtain ⟨-, hc1⟩ :=
    phi_zero_eq_zero_and_eq_one_of_projectiveKernel_eq_bot (DFunLike.ne_iff.mp hT) hTcov hbot
  exact ⟨hbot, hc1, A, hA_unit, hΦA⟩

/-- **Automatic invertible linearity of covariant operator distortions (Borel-measurable form)**:
for any nonzero continuous linear operator `T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfying
`IsOperatorCovariant T c Φ` with Borel-measurable `Φ`, `projectiveKernel T = ⊥`, `c = 1`, and `Φ`
is represented by an invertible real matrix `A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ`. -/
theorem exists_isUnit_matrix_of_isOperatorCovariant_of_measurable
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hΦ : Measurable Φ) :
    projectiveKernel T = ⊥ ∧ c = 1 ∧
      ∃ A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ, IsUnit A ∧
        ∀ z : EuclideanSpace ℝ (κ ⊕ κ), Φ z = Matrix.toEuclideanLin A z :=
  exists_isUnit_matrix_of_isOperatorCovariant_of_nullMeasurable hT hTcov hΦ.nullMeasurable

/-- **Operator-level metaplectic classification under null-measurable distortion**: if a nonzero
continuous linear operator `T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfies `IsOperatorCovariant T c Φ`
with `NullMeasurable Φ volume`, then `c = 1` and there exist a unique symplectic matrix
`A : Matrix.symplecticGroup κ ℝ` satisfying `∀ z, Φ z = Matrix.toEuclideanLin A.1 z` and a unique
nonzero scalar `a : ℂ` satisfying `∀ F, T F = a • (metaplecticSchwartz A F : 𝓢')`. -/
theorem existsUnique_metaplectic_of_isOperatorCovariant_of_nullMeasurable
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hΦ : NullMeasurable Φ volume) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup κ ℝ,
      (∀ z, Φ z = Matrix.toEuclideanLin A.1 z) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ F : 𝓢(EuclideanSpace ℝ κ, ℂ),
          T F = a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)) := by
  obtain ⟨-, -, A₀, -, hΦA₀⟩ :=
    exists_isUnit_matrix_of_isOperatorCovariant_of_nullMeasurable hT hTcov hΦ
  have hΦ_cont : Continuous Φ :=
    (funext hΦA₀) ▸ LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A₀)
  exact existsUnique_metaplectic_of_isOperatorCovariant_of_continuous hT hTcov hΦ_cont

/-- **Operator-level metaplectic classification under Borel-measurable distortion**: if a nonzero
continuous linear operator `T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfies `IsOperatorCovariant T c Φ`
with Borel-measurable `Φ`, then `c = 1` and there exist a unique symplectic matrix
`A : Matrix.symplecticGroup κ ℝ` representing `Φ` and a unique nonzero scalar `a : ℂ` such that
`T F = a • (metaplecticSchwartz A F : 𝓢')` for all `F`. -/
theorem existsUnique_metaplectic_of_isOperatorCovariant_of_measurable
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hΦ : Measurable Φ) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup κ ℝ,
      (∀ z, Φ z = Matrix.toEuclideanLin A.1 z) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ F : 𝓢(EuclideanSpace ℝ κ, ℂ),
          T F = a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)) :=
  existsUnique_metaplectic_of_isOperatorCovariant_of_nullMeasurable hT hTcov hΦ.nullMeasurable

end OperatorMainTheorem

/-! ### Part 2: Characterization of Covariant Bilinear Time-Frequency Representations -/

section BilinearMainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strengthened metaplectic classification of covariant bilinear representations**: for any
nonzero separately weak*-continuous `ℂ`-bilinear map
`R : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` satisfying `IsBilinearCovariant R c Φ_R`
with `NullMeasurable Φ_R volume`, one has `c = 1`, a unique symplectic matrix
`A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` with
`∀ z, Φ_R z = Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)`, and a unique nonzero scalar
`a : ℂ` such that `R f g = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')` for all `f, g`. -/
theorem existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : NullMeasurable Φ_R volume) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup (ι ⊕ ι) ℝ,
      (∀ z, Φ_R z = Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
          R f g = a • (metaplecticSchwartz A (sumTensor f g) :
            𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  obtain ⟨T, ⟨hTR, hT_ne, hTcov, _⟩, -⟩ :=
    existsUnique_covariant_linearExtension hR_ne hR₁ hR₂ hRcov
  have hΦ_null : NullMeasurable (bilinearToOperatorDistortion Φ_R) volume :=
    (funext (bilinearToOperatorDistortion_apply Φ_R)) ▸ hΦ_R.comp_quasiMeasurePreserving
      (phaseSpaceTensorPerm ι ι).symm.measurePreserving.quasiMeasurePreserving
  obtain ⟨hc1, A, ⟨hAΦ, a, ⟨ha_ne, hTF⟩, ha_uniq⟩, hA_uniq⟩ :=
    existsUnique_metaplectic_of_isOperatorCovariant_of_nullMeasurable hT_ne hTcov hΦ_null
  have hTR_equiv : ∀ (A' : Matrix.symplecticGroup (ι ⊕ ι) ℝ) (a' : ℂ),
      (∀ f g, R f g = a' • (metaplecticSchwartz A' (sumTensor f g) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))) ↔
        (∀ F, T F = a' • (metaplecticSchwartz A' F : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))) :=
    fun A' a' ↦ ⟨fun hR' F ↦ DFunLike.congr_fun
      (continuousLinearMap_ext_sumTensor
        (T₂ := a' • ((SchwartzMap.toTemperedDistributionCLM _ ℂ volume).comp
          (metaplecticSchwartz A').toContinuousLinearMap))
        fun f g ↦ (hTR f g).trans (hR' f g)) F,
      fun hT' f g ↦ (hTR f g).symm.trans (hT' (sumTensor f g))⟩
  refine ⟨hc1, A, ⟨fun z ↦ ?_, a, ⟨ha_ne, (hTR_equiv A a).mpr hTF⟩,
    fun a' ⟨ha'_ne, ha'⟩ ↦ ha_uniq a' ⟨ha'_ne, (hTR_equiv A a').mp ha'⟩⟩,
    fun A' ⟨hA'Φ, a', ⟨ha'_ne, ha'⟩, _⟩ ↦ hA_uniq A' ⟨fun w ↦ ?_, ?_⟩⟩
  · simpa only [bilinearToOperatorDistortion_apply, LinearIsometryEquiv.symm_apply_apply] using
      hAΦ (phaseSpaceTensorPerm ι ι z)
  · rw [bilinearToOperatorDistortion_apply, hA'Φ, LinearIsometryEquiv.apply_symm_apply]
  · refine ⟨a', ⟨ha'_ne, (hTR_equiv A' a').mp ha'⟩, fun a'' ⟨_, ha''⟩ ↦ ?_⟩
    have h1 := (hTR_equiv A' a').mp ha'
    let g₀ : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (ι ⊕ ι)) (b := (1 : ℂ)) (by norm_num)
    have hsub : (a'' - a') • (metaplecticSchwartz A' g₀ : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) = 0 := by
      rw [sub_smul, ← ha'' g₀, ← h1 g₀, sub_self]
    have hg_ne : (metaplecticSchwartz A' g₀ : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) ≠ 0 := fun h0 ↦
      gaussian_ne_zero <| (metaplecticSchwartz A').injective <|
        (toTemperedDistributionCLM_injective (h0.trans (map_zero _).symm)).trans
          (map_zero (metaplecticSchwartz A')).symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg_ne)

/-- **Characterization of metaplectic time-frequency representations**: let
`R : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` be a nonzero separately weak*-continuous
bilinear mapping satisfying `IsBilinearCovariant R c Φ_R` with a Borel-measurable distortion
`Φ_R`. Then there exist a nonzero scalar `a : ℂ` and a symplectic matrix
`A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` such that
`R f g = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')` for all `f, g ∈ 𝓢(E_ι, ℂ)`. -/
theorem exists_metaplectic_of_isBilinearCovariant_of_measurable
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    ∃ (a : ℂ) (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ), a ≠ 0 ∧
      ∀ (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R f g = a • (metaplecticSchwartz A (sumTensor f g) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  obtain ⟨-, A, ⟨-, a, ⟨ha_ne, hR⟩, -⟩, -⟩ :=
    existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable hR_ne hR₁ hR₂ hRcov
      hΦ_R.nullMeasurable
  exact ⟨a, A, ha_ne, hR⟩

/-- **Sequential weak*-continuity form of the metaplectic characterization**: if a nonzero
`ℂ`-bilinear mapping `R : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` is separately
sequentially continuous in the weak* topology on `𝓢'(E_{ι ⊕ ι}, ℂ)` and satisfies
`IsBilinearCovariant R c Φ_R` for a Borel-measurable map `Φ_R`, then there exist `a ≠ 0` and
`A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` such that
`R f g = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')` for all `f, g`. -/
theorem exists_metaplectic_of_seq_isBilinearCovariant_of_measurable
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0)
    (hR_seq₁ : ∀ g (fn : ℕ → 𝓢(EuclideanSpace ℝ ι, ℂ)) f,
      Tendsto fn atTop (𝓝 f) → ∀ H, Tendsto (fun n ↦ R (fn n) g H) atTop (𝓝 (R f g H)))
    (hR_seq₂ : ∀ f (gn : ℕ → 𝓢(EuclideanSpace ℝ ι, ℂ)) g,
      Tendsto gn atTop (𝓝 g) → ∀ H, Tendsto (fun n ↦ R f (gn n) H) atTop (𝓝 (R f g H)))
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    ∃ (a : ℂ) (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ), a ≠ 0 ∧
      ∀ (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R f g = a • (metaplecticSchwartz A (sumTensor f g) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  obtain ⟨hR₁, hR₂⟩ := (separatelyContinuous_bilinear_iff_seq_tendsto R).mpr
    ⟨fun g H fn f hfn ↦ hR_seq₁ g fn f hfn H, fun f H gn g hgn ↦ hR_seq₂ f gn g hgn H⟩
  exact exists_metaplectic_of_isBilinearCovariant_of_measurable hR_ne hR₁ hR₂ hRcov hΦ_R

/-- **Full equivalence characterization of metaplectic bilinear time-frequency representations**:
a `ℂ`-bilinear map `R : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` is nonzero, separately
weak*-continuous, and satisfies `IsBilinearCovariant R c Φ_R` for some scalar `c : ℂ` and some
Borel-measurable distortion `Φ_R` if and only if there exist `a : ℂ` (`a ≠ 0`) and
`A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` such that
`R f g = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')` for all `f, g`. -/
theorem isBilinearCovariant_measurable_iff_exists_metaplectic
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) :
    (R ≠ 0 ∧ (∀ g, Continuous fun f ↦ R f g) ∧ (∀ f, Continuous fun g ↦ R f g) ∧
      ∃ (c : ℂ) (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →
          EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))),
        Measurable Φ_R ∧ IsBilinearCovariant R c Φ_R) ↔
    ∃ (a : ℂ) (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ), a ≠ 0 ∧
      ∀ (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R f g = a • (metaplecticSchwartz A (sumTensor f g) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  refine ⟨fun ⟨hR_ne, hR₁, hR₂, c, Φ_R, hΦ_R, hRcov⟩ ↦
    exists_metaplectic_of_isBilinearCovariant_of_measurable hR_ne hR₁ hR₂ hRcov hΦ_R, ?_⟩
  rintro ⟨a, A, ha, hR⟩
  let ιS' := SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (ι ⊕ ι)) ℂ volume
  let T : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
    a • (ιS'.comp (metaplecticSchwartz A).toContinuousLinearMap)
  have hR_eq : R = sumTensorBilin.compr₂ T.toLinearMap :=
    LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ by
      simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply, T, ιS',
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact hR f g
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    let g₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (1 : ℂ)) (by norm_num)
    have hev := (LinearMap.congr_fun (LinearMap.congr_fun h0 g₀) g₀).symm.trans (hR g₀ g₀)
    simp only [LinearMap.zero_apply] at hev
    have hmeta0 := (smul_eq_zero.mp hev.symm).resolve_left ha
    have hten0 := (metaplecticSchwartz A).injective
      ((toTemperedDistributionCLM_injective (hmeta0.trans (map_zero ιS').symm)).trans
        (map_zero (metaplecticSchwartz A)).symm)
    rcases (sumTensor_eq_zero_iff g₀ g₀).mp hten0 with hg | hg <;> exact gaussian_ne_zero hg
  refine ⟨hR_ne,
    fun g ↦ (T.continuous.comp (continuous_sumTensor_left g)).congr fun f ↦ (hR f g).symm,
    fun f ↦ (T.continuous.comp (continuous_sumTensor_right f)).congr fun g ↦ (hR f g).symm,
    1, _, ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A.1)).comp
      (phaseSpaceTensorPerm ι ι).continuous).measurable,
    hR_eq ▸ isBilinearCovariant_smul_metaplecticSchwartz a A⟩

end BilinearMainTheorem

/-! ### Part 3: Structural Consequences of General Covariance -/

section CorollariesFromMain

variable {ι : Type*} [Fintype ι]

/-- **Uniqueness and continuous linearity of `Φ_R`**: if `R` is a nonzero separately
weak*-continuous bilinear mapping satisfying `IsBilinearCovariant R c Φ_R` with `Measurable Φ_R`,
then `c = 1`, any pair `(c', Φ')` (not assumed measurable) satisfying `IsBilinearCovariant R c' Φ'`
has `c' = 1` and `Φ' = Φ_R`, and `Φ_R` is given by a unique continuous `ℝ`-linear endomorphism `L`
of `EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))`. -/
theorem cor_from_main_phi_unique_and_linear
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    c = 1 ∧
      (∀ (c' : ℂ) (Φ' : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →
          EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))),
        IsBilinearCovariant R c' Φ' → c' = 1 ∧ Φ' = Φ_R) ∧
      ∃! L : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →L[ℝ]
          EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)),
        ∀ z, Φ_R z = L z := by
  classical
  obtain ⟨hc1, A, ⟨hAΦ, a, ⟨ha_ne, hR⟩, -⟩, -⟩ :=
    existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable hR_ne hR₁ hR₂ hRcov
      hΦ_R.nullMeasurable
  have hR_eq : R = sumTensorBilin.compr₂
      ((a • ((SchwartzMap.toTemperedDistributionCLM _ ℂ volume).comp
        (metaplecticSchwartz A).toContinuousLinearMap)).toLinearMap) :=
    LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ by
      simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact hR f g
  refine ⟨hc1, fun c' Φ' hcov' ↦ ?_, ?_⟩
  · rw [hR_eq] at hcov'
    obtain ⟨hΦ'_eq, hc'1⟩ :=
      eq_and_eq_one_of_isBilinearCovariant_smul_metaplecticSchwartz ha_ne A hcov'
    exact ⟨hc'1, hΦ'_eq.trans (funext hAΦ).symm⟩
  · let LA := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.1)
    exact ⟨LA.comp (phaseSpaceTensorPerm ι ι).toContinuousLinearEquiv.toContinuousLinearMap,
      hAΦ, fun L' hL' ↦ ContinuousLinearMap.ext fun z ↦ (hL' z).symm.trans (hAΦ z)⟩

/-- **Schwartz range lifting**: under the hypotheses of the metaplectic characterization, `R`
factors through a jointly continuous `ℂ`-bilinear map
`R_S : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_{ι ⊕ ι}, ℂ)`. -/
theorem cor_from_main_maps_into_schwartz
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    ∃ R_S : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ),
      Continuous (fun p : 𝓢(EuclideanSpace ℝ ι, ℂ) × 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ R_S p.1 p.2) ∧
      ∀ f g, R f g = (R_S f g : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  classical
  obtain ⟨a, A, -, hR⟩ :=
    exists_metaplectic_of_isBilinearCovariant_of_measurable hR_ne hR₁ hR₂ hRcov hΦ_R
  let S : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
    a • (metaplecticSchwartz A).toContinuousLinearMap
  let R_S := sumTensorBilin.compr₂ S.toLinearMap
  have hRS_apply : ∀ f g, R_S f g = a • metaplecticSchwartz A (sumTensor f g) := fun f g ↦ by
    simp [R_S, S]
  refine ⟨R_S, (S.continuous.comp continuous_sumTensor).congr
    (fun p ↦ (hRS_apply p.1 p.2).symm), fun f g ↦ ?_⟩
  rw [hR f g, hRS_apply, map_smul]

/-- **Non-degeneracy of covariant time-frequency representations**: under separate weak* continuity
and `IsBilinearCovariant R c Φ_R` for `R ≠ 0` with `Measurable Φ_R`, `R f g = 0 ↔ f = 0 ∨ g = 0`,
and consequently `R` has trivial left and right radicals. -/
theorem cor_from_main_nondegenerate
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    (∀ f g, R f g = 0 ↔ f = 0 ∨ g = 0) ∧
      (∀ f, (∀ g, R f g = 0) → f = 0) ∧
      (∀ g, (∀ f, R f g = 0) → g = 0) := by
  classical
  obtain ⟨a, A, ha_ne, hR⟩ :=
    exists_metaplectic_of_isBilinearCovariant_of_measurable hR_ne hR₁ hR₂ hRcov hΦ_R
  have hzero : ∀ f g, R f g = 0 ↔ f = 0 ∨ g = 0 := fun f g ↦ by
    rw [hR f g, smul_eq_zero, or_iff_right ha_ne]
    refine ⟨fun h0 ↦ (sumTensor_eq_zero_iff f g).mp <| (metaplecticSchwartz A).injective <|
      (toTemperedDistributionCLM_injective (h0.trans (map_zero _).symm)).trans
        (map_zero (metaplecticSchwartz A)).symm, fun hfg ↦ ?_⟩
    rcases hfg with rfl | rfl <;> simp
  let g₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (1 : ℂ)) (by norm_num)
  exact ⟨hzero,
    fun f hf ↦ ((hzero f g₀).mp (hf g₀)).resolve_right gaussian_ne_zero,
    fun g hg ↦ ((hzero g₀ g).mp (hg g₀)).resolve_left gaussian_ne_zero⟩

/-- **`L²` scaled isometry extension**: under the hypotheses of the metaplectic characterization,
there exist `a ≠ 0` and a `ℂ`-bilinear operator
`R_L2 : L²(E_ι, ℂ) →ₗ[ℂ] L²(E_ι, ℂ) →ₗ[ℂ] L²(E_{ι ⊕ ι}, ℂ)` extending `R` on Schwartz inputs and
satisfying `‖R_L2 u v‖ = ‖a‖ * ‖u‖ * ‖v‖` for all `u, v ∈ L²(E_ι, ℂ)`. -/
theorem cor_from_main_lp2_isometry_extension
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    ∃ (a : ℂ) (R_L2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →ₗ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι)))),
      a ≠ 0 ∧
      (∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
        (R_L2 (f.toLp 2) (g.toLp 2) : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) = R f g) ∧
      ∀ u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
        ‖R_L2 u v‖ = ‖a‖ * ‖u‖ * ‖v‖ := by
  classical
  obtain ⟨a, A, ha_ne, hR⟩ :=
    exists_metaplectic_of_isBilinearCovariant_of_measurable hR_ne hR₁ hR₂ hRcov hΦ_R
  let M : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) :=
    a • (metaplecticLp A).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨a, lpTensorPostcomp M, ha_ne, fun f g ↦ ?_, fun u v ↦ ?_⟩
  · rw [lpTensorPostcomp_apply]
    simp only [M, smul_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [lpTensor_toLp, ← toLp_metaplecticSchwartz, Lp.toTemperedDistribution_smul,
      Lp.toTemperedDistribution_toLp_eq, hR f g]
  · rw [lpTensorPostcomp_apply]
    simp only [M, smul_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, norm_smul, metaplecticLp_norm_eq,
      norm_lpTensor, mul_assoc]

/-- **Multi-space dense linear span of the range**: under the hypotheses of the metaplectic
characterization, `R` lifts to `R_S : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_{ι ⊕ ι}, ℂ)` such that
the `ℂ`-linear span of `{ R_S f g | f, g ∈ 𝓢(E_ι, ℂ) }` is dense in `𝓢(E_{ι ⊕ ι}, ℂ)`, norm-dense
in `L²(E_{ι ⊕ ι}, ℂ)` (the ambient `2d`-variable Lebesgue space on `EuclideanSpace ℝ (ι ⊕ ι)`,
where the source paper's macro `\lrd` is a typographical slip for `\lrdd`), and weak*-dense in
`𝓢'(E_{ι ⊕ ι}, ℂ)`. -/
theorem cor_from_main_dense_range
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (hΦ_R : Measurable Φ_R) :
    ∃ R_S : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
        𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ),
      (∀ f g, R f g = (R_S f g : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))) ∧
      Dense (Submodule.span ℂ { F | ∃ f g, F = R_S f g } :
        Set 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) ∧
      Dense (Submodule.span ℂ { F | ∃ f g, F = (R_S f g).toLp 2 } :
        Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))))) ∧
      Dense (Submodule.span ℂ { u | ∃ f g, u = R f g } :
        Set 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  classical
  obtain ⟨a, A, ha_ne, hR⟩ :=
    exists_metaplectic_of_isBilinearCovariant_of_measurable hR_ne hR₁ hR₂ hRcov hΦ_R
  let S : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
    a • (metaplecticSchwartz A).toContinuousLinearMap
  let R_S := sumTensorBilin.compr₂ S.toLinearMap
  have hRS_S : ∀ f g, R_S f g = S (sumTensor f g) := fun f g ↦ by simp [R_S]
  have hRS_eq : ∀ f g, R f g = (R_S f g : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := fun f g ↦ by
    rw [hR f g, hRS_S]
    change a • _ = SchwartzMap.toTemperedDistributionCLM _ ℂ volume
      (a • metaplecticSchwartz A (sumTensor f g))
    rw [map_smul]
  have hS_surj : Surjective S := fun G ↦
    ⟨a⁻¹ • (metaplecticSchwartz A).symm G, by
      change a • metaplecticSchwartz A (a⁻¹ • (metaplecticSchwartz A).symm G) = G
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ ha_ne]⟩
  have hdense_S : Dense (Submodule.span ℂ { F | ∃ f g, F = R_S f g } :
      Set 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) :=
    dense_span_image_of_denseRange S hS_surj.denseRange dense_span_sumTensor_schwartz
      (by rintro _ ⟨f, g, rfl⟩; exact ⟨f, g, (hRS_S f g).symm⟩)
  exact ⟨R_S, hRS_eq, hdense_S,
    dense_span_image_of_denseRange
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))))
      (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (ι ⊕ ι)) (F := ℂ)
        (μ := volume) (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      hdense_S (by rintro _ ⟨f, g, rfl⟩; exact ⟨f, g, rfl⟩),
    dense_span_image_of_denseRange
      (SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (ι ⊕ ι)) ℂ volume)
      dense_range_toTemperedDistributionCLM hdense_S
      (by rintro _ ⟨f, g, rfl⟩; exact ⟨f, g, (hRS_eq f g).symm⟩)⟩

end CorollariesFromMain

/-! ### Part 4: Sesquilinear Time-Frequency Representations -/

/-- Linear isometric involution on double phase space `EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))`
negating the second frequency block: `((x₁, ω₁), (x₂, ω₂)) ↦ ((x₁, ω₁), (x₂, -ω₂))`. -/
def phaseSpaceSignFlipRight (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) where
  toFun z := WithLp.toLp 2
    (Sum.elim (fun m ↦ z (.inl m))
      (Sum.elim (fun i ↦ z (.inr (.inl i))) (fun i ↦ -z (.inr (.inr i)))))
  invFun z := WithLp.toLp 2
    (Sum.elim (fun m ↦ z (.inl m))
      (Sum.elim (fun i ↦ z (.inr (.inl i))) (fun i ↦ -z (.inr (.inr i)))))
  left_inv z := by ext k; rcases k with (m | (i | i)) <;> simp
  right_inv z := by ext k; rcases k with (m | (i | i)) <;> simp
  map_add' z w := by ext k; rcases k with (m | (i | i)) <;> simp [add_comm]
  map_smul' r z := by ext k; rcases k with (m | (i | i)) <;> simp
  norm_map' z := by
    set w : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) := WithLp.toLp 2
      (Sum.elim (fun m ↦ z (.inl m))
        (Sum.elim (fun i ↦ z (.inr (.inl i))) (fun i ↦ -z (.inr (.inr i)))))
    change ‖w‖ = ‖z‖
    have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [w]
    nlinarith [norm_nonneg w, norm_nonneg z]

/-- Definitional unfolding of `Papers.arxiv_2505_03218.phaseSpaceSignFlipRight`. -/
theorem phaseSpaceSignFlipRight_def (ι : Type*) [Fintype ι]
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    phaseSpaceSignFlipRight ι z = WithLp.toLp 2
      (Sum.elim (fun m ↦ z (.inl m))
        (Sum.elim (fun i ↦ z (.inr (.inl i))) (fun i ↦ -z (.inr (.inr i))))) := by rfl

@[simp, grind =] theorem phaseSpaceSignFlipRight_symm (ι : Type*) [Fintype ι] :
    (phaseSpaceSignFlipRight ι).symm = phaseSpaceSignFlipRight ι :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

section SesquilinearDefs

variable {ι : Type*} [Fintype ι]

@[simp, grind =] theorem phaseSpaceSignFlipRight_apply_inl
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) (m : ι ⊕ ι) :
    phaseSpaceSignFlipRight ι z (.inl m) = z (.inl m) := by rfl
@[simp, grind =] theorem phaseSpaceSignFlipRight_apply_inr_inl
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) (i : ι) :
    phaseSpaceSignFlipRight ι z (.inr (.inl i)) = z (.inr (.inl i)) := by rfl
@[simp, grind =] theorem phaseSpaceSignFlipRight_apply_inr_inr
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) (i : ι) :
    phaseSpaceSignFlipRight ι z (.inr (.inr i)) = -z (.inr (.inr i)) := by rfl
@[simp, grind =] theorem phaseSpaceSignFlipRight_self
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    phaseSpaceSignFlipRight ι (phaseSpaceSignFlipRight ι z) = z := by
  ext k; rcases k with (m | (i | i)) <;> simp
/-- Evaluation of `Papers.arxiv_2505_03218.phaseSpaceSignFlipRight` on a pair packed via
`EuclideanSpace.sumEquivProd.symm`. -/
@[grind =] theorem phaseSpaceSignFlipRight_sumEquivProd_symm
    (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) :
    phaseSpaceSignFlipRight ι
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm (lam, gam)) =
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm
        (lam, phaseSpaceMk (phaseSpacePos gam) (-phaseSpaceFreq gam)) := by
  ext k; rcases k with (m | (i | i)) <;> simp

/-- General time-frequency covariance `R_sesq (ρ(λ) f) (ρ(γ) g) = c • ρ(Φ_sesq (λ, γ)) (R_sesq f g)`
for a sesquilinear time-frequency representation
`R_sesq : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ⋆[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)`. -/
def IsSesquilinearCovariant
    (R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (c : ℂ)
    (Φ_sesq : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    Prop :=
  ∀ (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
    R_sesq (tfShiftSchwartz lam f) (tfShiftSchwartz gam g) =
      c • tfShiftTempered
        (Φ_sesq ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm (lam, gam)))
        (R_sesq f g)

/-- Definitional characterization of `Papers.arxiv_2505_03218.IsSesquilinearCovariant`. -/
theorem isSesquilinearCovariant_def
    (R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (c : ℂ)
    (Φ_sesq : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    IsSesquilinearCovariant R_sesq c Φ_sesq =
      ∀ (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R_sesq (tfShiftSchwartz lam f) (tfShiftSchwartz gam g) =
          c • tfShiftTempered
            (Φ_sesq ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm
              (lam, gam)))
            (R_sesq f g) := by rfl

@[simp, grind =] theorem isSesquilinearCovariant_iff
    {R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)} {c : ℂ}
    {Φ_sesq : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))} :
    IsSesquilinearCovariant R_sesq c Φ_sesq ↔
      ∀ (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R_sesq (tfShiftSchwartz lam f) (tfShiftSchwartz gam g) =
          c • tfShiftTempered
            (Φ_sesq ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm
              (lam, gam)))
            (R_sesq f g) := by rfl

/-- Linear isomorphism converting a `ℂ`-bilinear time-frequency representation `R` into its
associated sesquilinear representation `(f, g) ↦ R f (conjSchwartz g)`. -/
def bilinearToSesquilinear :
    (𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) ≃ₗ[ℂ]
    (𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) where
  toFun R :=
    { toFun := fun f ↦
        { toFun := fun g ↦ R f (conjSchwartz g)
          map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add]
          map_smul' := fun α g ↦ by rw [conjSchwartz_smul, map_smul] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by simp
      map_smul' := fun α f ↦ LinearMap.ext fun g ↦ by simp }
  invFun R_sesq :=
    { toFun := fun f ↦
        { toFun := fun g ↦ R_sesq f (conjSchwartz g)
          map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add]
          map_smul' := fun α g ↦ by
            rw [conjSchwartz_smul, map_smulₛₗ, starRingEnd_self_apply]; rfl }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by simp
      map_smul' := fun α f ↦ LinearMap.ext fun g ↦ by simp }
  left_inv R := LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ by
    change R f (conjSchwartz (conjSchwartz g)) = R f g; rw [conjSchwartz_conjSchwartz]
  right_inv R_sesq := LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ by
    change R_sesq f (conjSchwartz (conjSchwartz g)) = R_sesq f g; rw [conjSchwartz_conjSchwartz]
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Definitional characterization of `Papers.arxiv_2505_03218.bilinearToSesquilinear`. -/
theorem bilinearToSesquilinear_def
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    bilinearToSesquilinear R f g = R f (conjSchwartz g) := by rfl

@[simp, grind =] theorem bilinearToSesquilinear_apply
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    bilinearToSesquilinear R f g = R f (conjSchwartz g) := by rfl

/-- Linear isomorphism converting a sesquilinear time-frequency representation `R_sesq` into its
associated `ℂ`-bilinear representation `(f, g) ↦ R_sesq f (conjSchwartz g)`. -/
def sesquilinearToBilinear :
    (𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) ≃ₗ[ℂ]
    (𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) :=
  bilinearToSesquilinear.symm

/-- Definitional characterization of `Papers.arxiv_2505_03218.sesquilinearToBilinear`. -/
theorem sesquilinearToBilinear_def :
    sesquilinearToBilinear (ι := ι) = bilinearToSesquilinear.symm := by rfl

@[simp, grind =] theorem sesquilinearToBilinear_apply
    (R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    sesquilinearToBilinear R_sesq f g = R_sesq f (conjSchwartz g) := by rfl
@[simp, grind =] theorem sesquilinearToBilinear_bilinearToSesquilinear
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) :
    sesquilinearToBilinear (bilinearToSesquilinear R) = R :=
  bilinearToSesquilinear.symm_apply_apply R
@[simp, grind =] theorem bilinearToSesquilinear_sesquilinearToBilinear
    (R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) :
    bilinearToSesquilinear (sesquilinearToBilinear R_sesq) = R_sesq :=
  bilinearToSesquilinear.apply_symm_apply R_sesq

/-- **Distortion correspondence between bilinear and sesquilinear covariance**: for any bilinear
time-frequency representation `R`, `bilinearToSesquilinear R` satisfies `IsSesquilinearCovariant`
with distortion `Φ_R ∘ phaseSpaceSignFlipRight ι` if and only if `R` satisfies
`IsBilinearCovariant R c Φ_R`. -/
theorem isSesquilinearCovariant_bilinearToSesquilinear_iff
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (c : ℂ)
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    IsSesquilinearCovariant (bilinearToSesquilinear R) c (Φ_R ∘ phaseSpaceSignFlipRight ι) ↔
      IsBilinearCovariant R c Φ_R := by
  rw [isSesquilinearCovariant_iff, isBilinearCovariant_iff]
  refine ⟨fun hsesq lam gam f g ↦ ?_, fun hbil lam gam f g ↦ ?_⟩
  · let gam' := phaseSpaceMk (phaseSpacePos gam) (-phaseSpaceFreq gam)
    have hgam' : phaseSpaceMk (phaseSpacePos gam') (-phaseSpaceFreq gam') = gam := by simp [gam']
    simpa only [bilinearToSesquilinear_apply, conjSchwartz_tfShiftSchwartz,
      conjSchwartz_conjSchwartz, Function.comp_apply, phaseSpaceSignFlipRight_sumEquivProd_symm,
      hgam'] using hsesq lam gam' f (conjSchwartz g)
  · rw [bilinearToSesquilinear_apply, bilinearToSesquilinear_apply, conjSchwartz_tfShiftSchwartz,
      hbil lam (phaseSpaceMk (phaseSpacePos gam) (-phaseSpaceFreq gam)) f (conjSchwartz g),
      Function.comp_apply, phaseSpaceSignFlipRight_sumEquivProd_symm]

/-- Dual distortion correspondence: `sesquilinearToBilinear R_sesq` satisfies `IsBilinearCovariant`
with distortion `Φ_sesq ∘ phaseSpaceSignFlipRight ι` if and only if `R_sesq` satisfies
`IsSesquilinearCovariant R_sesq c Φ_sesq`. -/
theorem isBilinearCovariant_sesquilinearToBilinear_iff
    (R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (c : ℂ)
    (Φ_sesq : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    IsBilinearCovariant (sesquilinearToBilinear R_sesq) c (Φ_sesq ∘ phaseSpaceSignFlipRight ι) ↔
      IsSesquilinearCovariant R_sesq c Φ_sesq := by
  rw [← isSesquilinearCovariant_bilinearToSesquilinear_iff,
    bilinearToSesquilinear_sesquilinearToBilinear]
  have hcomp : (Φ_sesq ∘ phaseSpaceSignFlipRight ι) ∘ phaseSpaceSignFlipRight ι = Φ_sesq :=
    funext fun z ↦ by simp
  rw [hcomp]

end SesquilinearDefs

section SesquilinearMainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strengthened metaplectic classification of covariant sesquilinear representations**: for any
nonzero separately weak*-continuous sesquilinear map
`R_sesq : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ⋆[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` satisfying
`IsSesquilinearCovariant R_sesq c Φ_sesq` with `NullMeasurable Φ_sesq volume`, one has `c = 1`, a
unique symplectic matrix `A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` representing `Φ_sesq` via
`phaseSpaceTensorPerm ι ι ∘ phaseSpaceSignFlipRight ι`, and a unique nonzero scalar `a : ℂ` such
that `R_sesq f g = a • (metaplecticSchwartz A (sumTensor f (conjSchwartz g)) : 𝓢')` for all `f, g`.
-/
theorem existsUnique_metaplectic_of_isSesquilinearCovariant_of_nullMeasurable
    {R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R_sesq ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R_sesq f g)
    (hR₂ : ∀ f, Continuous fun g ↦ R_sesq f g) {c : ℂ}
    {Φ_sesq : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsSesquilinearCovariant R_sesq c Φ_sesq) (hΦ_sesq : NullMeasurable Φ_sesq volume) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup (ι ⊕ ι) ℝ,
      (∀ z, Φ_sesq z =
        Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι (phaseSpaceSignFlipRight ι z))) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
          R_sesq f g = a • (metaplecticSchwartz A (sumTensor f (conjSchwartz g)) :
            𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  let R := sesquilinearToBilinear R_sesq
  have hRb_ne : R ≠ 0 := by simpa [R] using hR_ne
  have hRb_cov : IsBilinearCovariant R c (Φ_sesq ∘ phaseSpaceSignFlipRight ι) :=
    (isBilinearCovariant_sesquilinearToBilinear_iff R_sesq c Φ_sesq).mpr hRcov
  have hΦb_null : NullMeasurable (Φ_sesq ∘ phaseSpaceSignFlipRight ι) volume :=
    hΦ_sesq.comp_quasiMeasurePreserving
      (phaseSpaceSignFlipRight ι).measurePreserving.quasiMeasurePreserving
  obtain ⟨hc1, A, ⟨hAΦ, a, ⟨ha_ne, hRb⟩, ha_uniq⟩, hA_uniq⟩ :=
    existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable hRb_ne
      (fun g ↦ hR₁ (conjSchwartz g)) (fun f ↦ (hR₂ f).comp conjSchwartz.continuous) hRb_cov
      hΦb_null
  have h_equiv : ∀ (A' : Matrix.symplecticGroup (ι ⊕ ι) ℝ) (a' : ℂ),
      (∀ f g, R_sesq f g = a' • (metaplecticSchwartz A' (sumTensor f (conjSchwartz g)) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))) ↔
        (∀ f g, R f g = a' • (metaplecticSchwartz A' (sumTensor f g) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))) := fun A' a' ↦
    ⟨fun hs f g ↦ by simpa [R] using hs f (conjSchwartz g),
     fun hb f g ↦ by simpa [R] using hb f (conjSchwartz g)⟩
  refine ⟨hc1, A, ⟨fun z ↦ ?_, a, ⟨ha_ne, (h_equiv A a).mpr hRb⟩,
      fun a' ⟨ha'_ne, ha'⟩ ↦ ha_uniq a' ⟨ha'_ne, (h_equiv A a').mp ha'⟩⟩,
    fun A' ⟨hA'Φ, hex'⟩ ↦ hA_uniq A' ⟨fun z ↦ ?_, ?_⟩⟩
  · simpa only [Function.comp_apply, phaseSpaceSignFlipRight_self] using
      hAΦ (phaseSpaceSignFlipRight ι z)
  · simpa only [Function.comp_apply, phaseSpaceSignFlipRight_self] using
      hA'Φ (phaseSpaceSignFlipRight ι z)
  · obtain ⟨a', ⟨ha'_ne, ha'⟩, ha'_uniq⟩ := hex'
    exact ⟨a', ⟨ha'_ne, (h_equiv A' a').mp ha'⟩,
      fun a'' ⟨ha''_ne, ha''⟩ ↦ ha'_uniq a'' ⟨ha''_ne, (h_equiv A' a'').mpr ha''⟩⟩

/-- **Metaplectic characterization of covariant sesquilinear time-frequency representations**: for
any nonzero separately weak*-continuous sesquilinear map
`R_sesq : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ⋆[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` satisfying
`IsSesquilinearCovariant R_sesq c Φ_sesq` with Borel-measurable `Φ_sesq`, there exist a nonzero
scalar `a : ℂ` and a symplectic matrix `A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` such that
`R_sesq f g = a • (metaplecticSchwartz A (sumTensor f (conjSchwartz g)) : 𝓢')` for all `f, g`. -/
theorem exists_metaplectic_of_isSesquilinearCovariant_of_measurable
    {R_sesq : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ⋆[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R_sesq ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R_sesq f g)
    (hR₂ : ∀ f, Continuous fun g ↦ R_sesq f g) {c : ℂ}
    {Φ_sesq : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsSesquilinearCovariant R_sesq c Φ_sesq) (hΦ_sesq : Measurable Φ_sesq) :
    ∃ (a : ℂ) (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ), a ≠ 0 ∧
      ∀ (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R_sesq f g = a • (metaplecticSchwartz A (sumTensor f (conjSchwartz g)) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  obtain ⟨-, A, ⟨-, a, ⟨ha_ne, hR⟩, -⟩, -⟩ :=
    existsUnique_metaplectic_of_isSesquilinearCovariant_of_nullMeasurable hR_ne hR₁ hR₂ hRcov
      hΦ_sesq.nullMeasurable
  exact ⟨a, A, ha_ne, hR⟩

end SesquilinearMainTheorem

/-! ### Part 5: Classical Cross-Wigner Distribution and Joint Hypothesis Verification -/

/-- Symmetric Wigner coordinate shear on `EuclideanSpace ℝ (ι ⊕ ι)` sending `(x, t)` to
`(x + (2 : ℝ)⁻¹ • t, x - (2 : ℝ)⁻¹ • t)`, with inverse `(u, v) ↦ ((2 : ℝ)⁻¹ • (u + v), u - v)`. -/
def shearWigner (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  ({ toFun := fun z ↦ phaseSpaceMk (phaseSpacePos z + (2 : ℝ)⁻¹ • phaseSpaceFreq z)
       (phaseSpacePos z - (2 : ℝ)⁻¹ • phaseSpaceFreq z)
     invFun := fun w ↦ phaseSpaceMk ((2 : ℝ)⁻¹ • (phaseSpacePos w + phaseSpaceFreq w))
       (phaseSpacePos w - phaseSpaceFreq w)
     left_inv := fun z ↦ by
       simp only [phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk]
       have h1 : (2 : ℝ)⁻¹ • ((phaseSpacePos z + (2 : ℝ)⁻¹ • phaseSpaceFreq z) +
           (phaseSpacePos z - (2 : ℝ)⁻¹ • phaseSpaceFreq z)) = phaseSpacePos z := by
         ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
       have h2 : (phaseSpacePos z + (2 : ℝ)⁻¹ • phaseSpaceFreq z) -
           (phaseSpacePos z - (2 : ℝ)⁻¹ • phaseSpaceFreq z) = phaseSpaceFreq z := by
         ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
       rw [h1, h2, phaseSpaceMk_pos_freq]
     right_inv := fun w ↦ by
       simp only [phaseSpacePos_phaseSpaceMk, phaseSpaceFreq_phaseSpaceMk]
       have h1 : (2 : ℝ)⁻¹ • (phaseSpacePos w + phaseSpaceFreq w) +
           (2 : ℝ)⁻¹ • (phaseSpacePos w - phaseSpaceFreq w) = phaseSpacePos w := by
         ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
       have h2 : (2 : ℝ)⁻¹ • (phaseSpacePos w + phaseSpaceFreq w) -
           (2 : ℝ)⁻¹ • (phaseSpacePos w - phaseSpaceFreq w) = phaseSpaceFreq w := by
         ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
       rw [h1, h2, phaseSpaceMk_pos_freq]
     map_add' := fun _ _ ↦ by simp only [map_add, smul_add]; ext k; cases k <;> simp <;> ring
     map_smul' := fun _ _ ↦ by
       simp only [map_smul, RingHom.id_apply]; ext k; cases k <;> simp <;> ring } :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι)).toContinuousLinearEquiv

/-- Definitional formula for `Papers.arxiv_2505_03218.shearWigner`. -/
theorem shearWigner_def (ι : Type*) [Fintype ι] (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    shearWigner ι z = phaseSpaceMk (phaseSpacePos z + (2 : ℝ)⁻¹ • phaseSpaceFreq z)
      (phaseSpacePos z - (2 : ℝ)⁻¹ • phaseSpaceFreq z) := by rfl

section CrossWignerConstruction

variable {ι : Type*} [Fintype ι]

@[simp, grind =] theorem shearWigner_apply (x t : EuclideanSpace ℝ ι) :
    shearWigner ι (phaseSpaceMk x t) =
      phaseSpaceMk (x + (2 : ℝ)⁻¹ • t) (x - (2 : ℝ)⁻¹ • t) := by simp [shearWigner_def]

@[simp, grind =] theorem shearWigner_symm_apply (u v : EuclideanSpace ℝ ι) :
    (shearWigner ι).symm (phaseSpaceMk u v) = phaseSpaceMk ((2 : ℝ)⁻¹ • (u + v)) (u - v) := by
  change phaseSpaceMk
      ((2 : ℝ)⁻¹ • (phaseSpacePos (phaseSpaceMk u v) + phaseSpaceFreq (phaseSpaceMk u v)))
      (phaseSpacePos (phaseSpaceMk u v) - phaseSpaceFreq (phaseSpaceMk u v)) = _
  simp

/-- Continuous linear partial Fourier transform `1 ⊗̂ 𝓕` in the second Euclidean variable on
`𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)`, constructed via `completedProjectiveTensorSumCLE`. -/
def partialFourierRight :
    𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
  (completedProjectiveTensorSumCLE ι ι).toContinuousLinearMap.comp
    ((CompletedProjectiveTensor.map (ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ ι, ℂ))
        (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ ι, ℂ))).comp
      (completedProjectiveTensorSumCLE ι ι).symm.toContinuousLinearMap)

/-- Definitional formula for `Papers.arxiv_2505_03218.partialFourierRight`. -/
theorem partialFourierRight_def :
    partialFourierRight (ι := ι) =
      (completedProjectiveTensorSumCLE ι ι).toContinuousLinearMap.comp
        ((CompletedProjectiveTensor.map (ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ ι, ℂ))
            (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ ι, ℂ))).comp
          (completedProjectiveTensorSumCLE ι ι).symm.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem partialFourierRight_sumTensor (φ ψ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    partialFourierRight (sumTensor φ ψ) = sumTensor φ (𝓕 ψ) := by
  rw [← completedProjectiveTensorSumCLE_tmul φ ψ, partialFourierRight_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply,
    FourierTransform.fourierCLM_apply, completedProjectiveTensorSumCLE_tmul]

private def inrPhaseSpaceCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  (phaseSpaceEquiv ι).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))

private lemma antilipschitz_inrPhaseSpaceCLM : AntilipschitzWith 1 (inrPhaseSpaceCLM (ι := ι)) := by
  refine AntilipschitzWith.of_le_mul_dist fun t₁ t₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  have hsq : ‖inrPhaseSpaceCLM (ι := ι) (t₁ - t₂)‖ ^ 2 = ‖t₁ - t₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp [inrPhaseSpaceCLM]
  nlinarith [norm_nonneg (inrPhaseSpaceCLM (ι := ι) (t₁ - t₂)), norm_nonneg (t₁ - t₂)]

private def sliceRightCLM (x : EuclideanSpace ℝ ι) :
    𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (SchwartzMap.compCLMOfAntilipschitz ℂ (inrPhaseSpaceCLM (ι := ι)).hasTemperateGrowth
    antilipschitz_inrPhaseSpaceCLM).comp
    (translateSchwartz (-phaseSpaceMk x 0)).toContinuousLinearMap

private lemma sliceRightCLM_apply (x : EuclideanSpace ℝ ι)
    (H : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (t : EuclideanSpace ℝ ι) :
    sliceRightCLM x H t = H (phaseSpaceMk x t) := by
  change translateSchwartz (-phaseSpaceMk x 0) H (inrPhaseSpaceCLM t) = H (phaseSpaceMk x t)
  have hinr : inrPhaseSpaceCLM t = phaseSpaceMk (0 : EuclideanSpace ℝ ι) t := by
    simp [inrPhaseSpaceCLM]
  rw [hinr, translateSchwartz_apply, sub_neg_eq_add, phaseSpaceMk_add, zero_add, add_zero]

/-- Pointwise integral evaluation of `partialFourierRight` at `phaseSpaceMk x ω`. -/
@[simp, grind =] theorem partialFourierRight_apply
    (H : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (x ω : EuclideanSpace ℝ ι) :
    partialFourierRight H (phaseSpaceMk x ω) =
      ∫ t : EuclideanSpace ℝ ι, H (phaseSpaceMk x t) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) := by
  let δ₂ : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ) := TemperedDistribution.delta (phaseSpaceMk x ω)
  let eval₂ : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ δ₂, map_continuous δ₂⟩
  let δ₁ : 𝓢'(EuclideanSpace ℝ ι, ℂ) := TemperedDistribution.delta ω
  let eval₁ : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ δ₁, map_continuous δ₁⟩
  let L₁ := eval₂.comp partialFourierRight
  let L₂ := eval₁.comp ((FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ ι, ℂ)).comp
    (sliceRightCLM x))
  have hL : L₁ = L₂ := continuousLinearMap_ext_sumTensor fun φ ψ ↦ by
    change partialFourierRight (sumTensor φ ψ) (phaseSpaceMk x ω) =
      (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ ι, ℂ) (sliceRightCLM x (sumTensor φ ψ))) ω
    have hslice : sliceRightCLM x (sumTensor φ ψ) = (φ x) • ψ := by
      ext t; rw [sliceRightCLM_apply, sumTensor_phaseSpaceMk, smul_apply, smul_eq_mul]
    rw [partialFourierRight_sumTensor, sumTensor_phaseSpaceMk, hslice, map_smul,
      FourierTransform.fourierCLM_apply, smul_apply, smul_eq_mul]
  have heq : partialFourierRight H (phaseSpaceMk x ω) = (𝓕 (sliceRightCLM x H)) ω :=
    DFunLike.congr_fun hL H
  rw [heq, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [sliceRightCLM_apply, smul_eq_mul, mul_comm, real_inner_comm t ω]
  congr 2; push_cast; ring

/-- The classical **cross-Wigner distribution** `W(f, g) ∈ 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ)` of two
Schwartz functions `f, g ∈ 𝓢(EuclideanSpace ℝ ι, ℂ)`, constructed by pulling back
`sumTensor f (conjSchwartz g)` along `shearWigner ι` and applying `partialFourierRight`. -/
def crossWigner (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
  partialFourierRight (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι)
    (sumTensor f (conjSchwartz g)))

/-- Definitional formula for `crossWigner` in terms of `partialFourierRight`,
`shearWigner`, and `sumTensor`. -/
theorem crossWigner_def (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner f g = partialFourierRight
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι)
        (sumTensor f (conjSchwartz g))) := by rfl

/-- **Pointwise integral formula for the cross-Wigner distribution**:
`W(f, g)(x, ω) = ∫ t, f(x + t/2) * conj(g(x - t/2)) * exp(-2π i ⟪ω, t⟫)`. -/
@[simp, grind =] theorem crossWigner_apply
    (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x ω : EuclideanSpace ℝ ι) :
    crossWigner f g (phaseSpaceMk x ω) =
      ∫ t : EuclideanSpace ℝ ι,
        f (x + (2 : ℝ)⁻¹ • t) * starRingEnd ℂ (g (x - (2 : ℝ)⁻¹ • t)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) := by
  rw [crossWigner_def, partialFourierRight_apply]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, shearWigner_apply,
    sumTensor_phaseSpaceMk, conjSchwartz_apply]

@[simp] theorem crossWigner_add_left (f₁ f₂ g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner (f₁ + f₂) g = crossWigner f₁ g + crossWigner f₂ g := by
  rw [crossWigner_def, crossWigner_def, crossWigner_def, sumTensor_add_left, map_add, map_add]
@[simp] theorem crossWigner_add_right (f g₁ g₂ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner f (g₁ + g₂) = crossWigner f g₁ + crossWigner f g₂ := by
  rw [crossWigner_def, crossWigner_def, crossWigner_def, map_add, sumTensor_add_right, map_add,
    map_add]
@[simp] theorem crossWigner_smul_left (α : ℂ) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner (α • f) g = α • crossWigner f g := by
  rw [crossWigner_def, crossWigner_def, sumTensor_smul_left, map_smul, map_smul]
@[simp] theorem crossWigner_smul_right (α : ℂ) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner f (α • g) = starRingEnd ℂ α • crossWigner f g := by
  rw [crossWigner_def, crossWigner_def, conjSchwartz_smul, sumTensor_smul_right, map_smul, map_smul]

/-- Joint continuity of `(f, g) ↦ crossWigner f g` on `𝓢(E_ι, ℂ) × 𝓢(E_ι, ℂ)`. -/
theorem continuous_crossWigner :
    Continuous (fun p : 𝓢(EuclideanSpace ℝ ι, ℂ) × 𝓢(EuclideanSpace ℝ ι, ℂ) ↦
      crossWigner p.1 p.2) :=
  (partialFourierRight.comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι))).continuous.comp
    (continuous_sumTensor.comp
      (continuous_fst.prodMk (conjSchwartz.continuous.comp continuous_snd)))

end CrossWignerConstruction

/-- Bilinearized cross-Wigner time-frequency representation
`R_W(f, g) = (crossWigner f (conjSchwartz g) : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))`. -/
def crossWignerBilinear (ι : Type*) [Fintype ι] :
    𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
  sumTensorBilin.compr₂
    (((SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (ι ⊕ ι)) ℂ volume).comp
      (partialFourierRight.comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι)))).toLinearMap)

/-- Definitional characterization of `Papers.arxiv_2505_03218.crossWignerBilinear`. -/
theorem crossWignerBilinear_def (ι : Type*) [Fintype ι] :
    crossWignerBilinear ι =
      sumTensorBilin.compr₂
        (((SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (ι ⊕ ι)) ℂ volume).comp
          (partialFourierRight.comp
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι)))).toLinearMap) := by rfl

@[simp, grind =] theorem crossWignerBilinear_apply {ι : Type*} [Fintype ι]
    (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWignerBilinear ι f g =
      (crossWigner f (conjSchwartz g) : 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  rw [crossWignerBilinear_def, crossWigner_def, conjSchwartz_conjSchwartz]
  simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply,
    ContinuousLinearMap.comp_apply]

section CrossWignerCovariance

/-- **General time-frequency shift covariance of the cross-Wigner distribution**: for all
`lam, mu : EuclideanSpace ℝ (ι ⊕ ι)` and `f, g : 𝓢(EuclideanSpace ℝ ι, ℂ)`,
`W(ρ(lam) f, ρ(mu) g) = ρ(((lam + mu) / 2, 𝒥 (lam - mu))) W(f, g)`. -/
theorem crossWigner_symmTFShiftSchwartz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam mu : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner (tfShiftSchwartz lam f) (tfShiftSchwartz mu g) =
      tfShiftSchwartz
        (phaseSpaceMk ((2 : ℝ)⁻¹ • (lam + mu))
          (Matrix.toEuclideanLin (stdSymplecticMatrix ι) (lam - mu)))
        (crossWigner f g) := by
  ext z; rw [← phaseSpaceMk_pos_freq z]
  set x := phaseSpacePos z; set ω := phaseSpaceFreq z
  set a := phaseSpacePos lam; set α := phaseSpaceFreq lam
  set b := phaseSpacePos mu; set β := phaseSpaceFreq mu
  set x' := x - (2 : ℝ)⁻¹ • (a + b); set ω' := ω - (2 : ℝ)⁻¹ • (α + β)
  set Zpos := (2 : ℝ)⁻¹ • (lam + mu)
  set Zfreq := Matrix.toEuclideanLin (stdSymplecticMatrix ι) (lam - mu)
  have hZpos : Zpos = phaseSpaceMk ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (α + β)) := by
    dsimp only [Zpos]
    rw [← phaseSpaceMk_pos_freq lam, ← phaseSpaceMk_pos_freq mu, phaseSpaceMk_add,
      phaseSpaceMk_smul]
  have hZfreq : Zfreq = phaseSpaceMk (α - β) (-(a - b)) := by
    have hsub : lam - mu = phaseSpaceMk (a - b) (α - β) := by
      rw [← phaseSpaceMk_pos_freq lam, ← phaseSpaceMk_pos_freq mu, phaseSpaceMk_sub]
    dsimp only [Zfreq]
    rw [hsub, toEuclideanLin_stdSymplecticMatrix, phaseSpacePos_phaseSpaceMk,
      phaseSpaceFreq_phaseSpaceMk]
  have hz_sub : phaseSpaceMk x ω - Zpos = phaseSpaceMk x' ω' := by rw [hZpos, phaseSpaceMk_sub]
  rw [tfShiftSchwartz_phaseSpaceMk, symmTFShiftSchwartz_apply, hz_sub,
    crossWigner_apply f g x' ω', ← integral_const_mul, crossWigner_apply,
    ← integral_add_right_eq_self (μ := volume)
      (fun t : EuclideanSpace ℝ ι ↦
        tfShiftSchwartz lam f (x + (2 : ℝ)⁻¹ • t) *
          starRingEnd ℂ (tfShiftSchwartz mu g (x - (2 : ℝ)⁻¹ • t)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) (a - b)]
  refine MeasureTheory.integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have harg₁ : x + (2 : ℝ)⁻¹ • (s + (a - b)) - a = x' + (2 : ℝ)⁻¹ • s := by
    ext i; simp only [x', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have harg₂ : x - (2 : ℝ)⁻¹ • (s + (a - b)) - b = x' - (2 : ℝ)⁻¹ • s := by
    ext i; simp only [x', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [tfShiftSchwartz_apply, tfShiftSchwartz_apply, harg₁, harg₂]
  simp only [a, α, b, β] at *
  rw [map_mul, map_mul, ← Complex.exp_conj, star_modulateChar, modulateChar_def, modulateChar_def,
    modulateChar_def]
  have hphase :
      Complex.exp (-Real.pi * Complex.I * (⟪α, a⟫_ℝ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪α, x + (2 : ℝ)⁻¹ • (s + (a - b))⟫_ℝ : ℂ)) *
        Complex.exp (starRingEnd ℂ (-Real.pi * Complex.I * (⟪β, b⟫_ℝ : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪-β, x - (2 : ℝ)⁻¹ • (s + (a - b))⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ω, s + (a - b)⟫_ℝ : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * (⟪Zfreq, Zpos⟫_ℝ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪Zfreq, phaseSpaceMk x ω⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ω', s⟫_ℝ : ℂ)) := by
    simp only [← Complex.exp_add]; congr 1
    rw [hZpos, hZfreq, inner_phaseSpaceMk, inner_phaseSpaceMk]
    simp only [ω', map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_neg_left, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a α, real_inner_comm a β, real_inner_comm b α, real_inner_comm b β,
      real_inner_comm a ω, real_inner_comm b ω]
    push_cast; ring
  linear_combination f (x' + (2 : ℝ)⁻¹ • s) * starRingEnd ℂ (g (x' - (2 : ℝ)⁻¹ • s)) * hphase

/-- **Diagonal time-frequency shift covariance of the cross-Wigner distribution**: applying the
same symmetric time-frequency shift `ρ(lam)` to both arguments translates `crossWigner f g` by
`lam`. -/
theorem crossWigner_diag_tfShiftSchwartz {ι : Type*} [Fintype ι]
    (lam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    crossWigner (tfShiftSchwartz lam f) (tfShiftSchwartz lam g) =
      translateSchwartz lam (crossWigner f g) := by
  classical
  rw [crossWigner_symmTFShiftSchwartz, sub_self, map_zero]
  have hhalf : (2 : ℝ)⁻¹ • (lam + lam) = lam := by rw [← two_smul ℝ lam, smul_smul]; norm_num
  rw [hhalf, tfShiftSchwartz_phaseSpaceMk]; ext z; simp [symmTFShiftSchwartz_apply]

/-- Linear phase-space distortion map `Φ_W` associated to the bilinearized cross-Wigner
representation `crossWignerBilinear`: on `(lam, mu)` with
`mu' = (phaseSpacePos mu, -phaseSpaceFreq mu)`, it produces
`((lam + mu') / 2, stdSymplecticMatrix ι * (lam - mu'))`. -/
def wignerDistortion (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  fun z ↦
    let p := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
      (phaseSpaceSignFlipRight ι z)
    phaseSpaceMk ((2 : ℝ)⁻¹ • (p.1 + p.2))
      (Matrix.toEuclideanLin (stdSymplecticMatrix ι) (p.1 - p.2))

/-- Definitional formula for `Papers.arxiv_2505_03218.wignerDistortion`. -/
theorem wignerDistortion_def (ι : Type*) [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    wignerDistortion ι z =
      let p := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
        (phaseSpaceSignFlipRight ι z)
      phaseSpaceMk ((2 : ℝ)⁻¹ • (p.1 + p.2))
        (Matrix.toEuclideanLin (stdSymplecticMatrix ι) (p.1 - p.2)) := by rfl

@[simp, grind =] theorem wignerDistortion_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    wignerDistortion ι z =
      phaseSpaceMk
        ((2 : ℝ)⁻¹ •
          ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
              (phaseSpaceSignFlipRight ι z)).1 +
            (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
              (phaseSpaceSignFlipRight ι z)).2))
        (Matrix.toEuclideanLin (stdSymplecticMatrix ι)
          ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
              (phaseSpaceSignFlipRight ι z)).1 -
            (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
              (phaseSpaceSignFlipRight ι z)).2)) := by rfl

/-- Evaluation of `Papers.arxiv_2505_03218.wignerDistortion` on `(lam, mu)` packed via
`EuclideanSpace.sumEquivProd.symm`. -/
@[grind =] theorem wignerDistortion_sumEquivProd_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam mu : EuclideanSpace ℝ (ι ⊕ ι)) :
    wignerDistortion ι
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm (lam, mu)) =
      let mu' := phaseSpaceMk (phaseSpacePos mu) (-phaseSpaceFreq mu)
      phaseSpaceMk ((2 : ℝ)⁻¹ • (lam + mu'))
        (Matrix.toEuclideanLin (stdSymplecticMatrix ι) (lam - mu')) := by
  simp only [wignerDistortion_def, phaseSpaceSignFlipRight_sumEquivProd_symm,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Joint hypothesis verification and metaplectic decomposition of `crossWignerBilinear`**: for
every finite index type `ι`, `crossWignerBilinear ι` satisfies all hypotheses of the main
characterization (`crossWignerBilinear ι ≠ 0`, separate weak* continuity,
`IsBilinearCovariant (crossWignerBilinear ι) 1 (wignerDistortion ι)`, and
`Measurable (wignerDistortion ι)`), and admits a unique symplectic matrix
`A_W : Matrix.symplecticGroup (ι ⊕ ι) ℝ` and nonzero scalar `a : ℂ` representing both
`wignerDistortion ι` and `crossWignerBilinear ι`. -/
theorem crossWignerBilinear_satisfies_main_theorem {ι : Type*} [Fintype ι] [DecidableEq ι] :
    crossWignerBilinear ι ≠ 0 ∧
      (∀ g, Continuous fun f ↦ crossWignerBilinear ι f g) ∧
      (∀ f, Continuous fun g ↦ crossWignerBilinear ι f g) ∧
      IsBilinearCovariant (crossWignerBilinear ι) 1 (wignerDistortion ι) ∧
      Measurable (wignerDistortion ι) ∧
      ∃! A_W : Matrix.symplecticGroup (ι ⊕ ι) ℝ,
        (∀ z, wignerDistortion ι z = Matrix.toEuclideanLin A_W.1 (phaseSpaceTensorPerm ι ι z)) ∧
        ∃! a : ℂ, a ≠ 0 ∧
          ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
            crossWignerBilinear ι f g =
              a • (metaplecticSchwartz A_W (sumTensor f g) :
                𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  let g₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := (1 : ℂ)) (by norm_num)
  have hg_even : ∀ u : EuclideanSpace ℝ ι, g₀ (-u) = g₀ u := fun u ↦ by simp [g₀, norm_neg]
  have hne : crossWignerBilinear ι ≠ 0 := fun h0 ↦ by
    have hev := (LinearMap.congr_fun (LinearMap.congr_fun h0 g₀) (conjSchwartz g₀)).symm.trans
      (crossWignerBilinear_apply g₀ (conjSchwartz g₀))
    rw [conjSchwartz_conjSchwartz, LinearMap.zero_apply, LinearMap.zero_apply] at hev
    have hW0 : crossWigner g₀ g₀ = 0 :=
      toTemperedDistributionCLM_injective (hev.symm.trans (map_zero _).symm)
    have hval := congrArg (fun H : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) ↦ H (phaseSpaceMk 0 0)) hW0
    rw [crossWigner_apply, zero_apply] at hval
    let H₀ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι)
      (sumTensor g₀ (conjSchwartz g₀))
    let ψ₀ : 𝓢(EuclideanSpace ℝ ι, ℂ) := sliceRightCLM 0 H₀
    have hψt : ∀ t : EuclideanSpace ℝ ι,
        ψ₀ t = g₀ ((2 : ℝ)⁻¹ • t) * starRingEnd ℂ (g₀ (-((2 : ℝ)⁻¹ • t))) := fun t ↦ by
      rw [sliceRightCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, shearWigner_apply, zero_add, zero_sub, sumTensor_phaseSpaceMk,
        conjSchwartz_apply]
    have hreal : ∀ t : EuclideanSpace ℝ ι,
        g₀ ((0 : EuclideanSpace ℝ ι) + (2 : ℝ)⁻¹ • t) *
          starRingEnd ℂ (g₀ ((0 : EuclideanSpace ℝ ι) - (2 : ℝ)⁻¹ • t)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪(0 : EuclideanSpace ℝ ι), t⟫_ℝ : ℂ)) =
        ((‖ψ₀ t‖ : ℝ) : ℂ) := fun t ↦ by
      rw [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_add,
        zero_sub, hg_even ((2 : ℝ)⁻¹ • t), RCLike.mul_conj, hψt t, hg_even ((2 : ℝ)⁻¹ • t),
        norm_mul, RCLike.norm_conj, ← sq, Complex.ofReal_pow]
      rfl
    simp_rw [hreal] at hval
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hval
    have hpos : 0 < ∫ t : EuclideanSpace ℝ ι, ‖ψ₀ t‖ :=
      integral_pos_of_integrable_nonneg_ne_zero (x := 0) ψ₀.continuous.norm ψ₀.integrable.norm
        (fun _ ↦ norm_nonneg _) (by rw [hψt 0]; simp [g₀])
    exact hpos.ne' hval
  let Wop := (SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (ι ⊕ ι)) ℂ volume).comp
    (partialFourierRight.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearWigner ι)))
  have hW_eq : ∀ f g, crossWignerBilinear ι f g = Wop (sumTensor f g) := fun f g ↦ by
    rw [crossWignerBilinear_def]
    simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply, Wop]
  have hcont₁ : ∀ g, Continuous fun f ↦ crossWignerBilinear ι f g := fun g ↦
    (Wop.continuous.comp (continuous_sumTensor_left g)).congr fun f ↦ (hW_eq f g).symm
  have hcont₂ : ∀ f, Continuous fun g ↦ crossWignerBilinear ι f g := fun f ↦
    (Wop.continuous.comp (continuous_sumTensor_right f)).congr fun g ↦ (hW_eq f g).symm
  have hcov : IsBilinearCovariant (crossWignerBilinear ι) 1 (wignerDistortion ι) := by
    rw [isBilinearCovariant_iff]; intro lam mu f g
    rw [one_smul, crossWignerBilinear_apply, crossWignerBilinear_apply,
      conjSchwartz_tfShiftSchwartz, crossWigner_symmTFShiftSchwartz,
      toTemperedDistribution_tfShiftSchwartz, wignerDistortion_sumEquivProd_symm]
  have hmeas : Measurable (wignerDistortion ι) := by
    let pMap := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).continuous.comp
      (phaseSpaceSignFlipRight ι).continuous
    let Jlin := LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanLin (stdSymplecticMatrix ι))
    exact (continuous_phaseSpaceMk.comp
      (((continuous_const_smul (2 : ℝ)⁻¹).comp
        ((continuous_fst.comp pMap).add (continuous_snd.comp pMap))).prodMk
        (Jlin.comp ((continuous_fst.comp pMap).sub (continuous_snd.comp pMap))))).measurable
  obtain ⟨-, hex⟩ := existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable
    hne hcont₁ hcont₂ hcov hmeas.nullMeasurable
  exact ⟨hne, hcont₁, hcont₂, hcov, hmeas, hex⟩

end CrossWignerCovariance

section SesquilinearWitnesses

/-- Non-vacuity and separation witness for `IsSesquilinearCovariant` on the nontrivial Schwartz
space `𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`:
1. The sesquilinear cross-Wigner representation `bilinearToSesquilinear (crossWignerBilinear _)` is
   nonzero, separately weak*-continuous, and satisfies `IsSesquilinearCovariant` with Borel
   measurable distortion;
2. There exists a nonzero separately weak*-continuous sesquilinear map failing
   `IsSesquilinearCovariant` for every scalar `c` and distortion `Φ`. -/
theorem sesquilinearCovariant_fin_one_witness :
    (∃ (R_sesq : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ]
          𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ⋆[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), ℂ))
        (Φ_sesq : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) →
          EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))),
        R_sesq ≠ 0 ∧ (∀ g, Continuous fun f ↦ R_sesq f g) ∧
        (∀ f, Continuous fun g ↦ R_sesq f g) ∧
        Measurable Φ_sesq ∧ IsSesquilinearCovariant R_sesq 1 Φ_sesq) ∧
    (∃ R_bad : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ]
          𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ⋆[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), ℂ),
        R_bad ≠ 0 ∧ (∀ g, Continuous fun f ↦ R_bad f g) ∧
        (∀ f, Continuous fun g ↦ R_bad f g) ∧
        ∀ c Φ_sesq, ¬ IsSesquilinearCovariant R_bad c Φ_sesq) := by
  obtain ⟨hW_ne, hW₁, hW₂, hW_cov, hW_meas, -⟩ :=
    crossWignerBilinear_satisfies_main_theorem (ι := Fin 1)
  let R_sesq := bilinearToSesquilinear (crossWignerBilinear (Fin 1))
  let Φ_sesq := wignerDistortion (Fin 1) ∘ phaseSpaceSignFlipRight (Fin 1)
  obtain ⟨-, R_bil_bad, hRbil_ne, hRbil₁, hRbil₂, hRbil_not⟩ := bilinearCovariant_fin_one_witness
  let R_bad := bilinearToSesquilinear R_bil_bad
  refine ⟨⟨R_sesq, Φ_sesq, by simpa [R_sesq] using hW_ne, fun g ↦ hW₁ (conjSchwartz g),
      fun f ↦ (hW₂ f).comp conjSchwartz.continuous,
      hW_meas.comp (phaseSpaceSignFlipRight (Fin 1)).continuous.measurable,
      (isSesquilinearCovariant_bilinearToSesquilinear_iff _ 1 _).mpr hW_cov⟩,
    ⟨R_bad, by simpa [R_bad] using hRbil_ne, fun g ↦ hRbil₁ (conjSchwartz g),
      fun f ↦ (hRbil₂ f).comp conjSchwartz.continuous, fun c Φ' hbad ↦ ?_⟩⟩
  have h := (isBilinearCovariant_sesquilinearToBilinear_iff R_bad c Φ').mpr hbad
  rw [sesquilinearToBilinear_bilinearToSesquilinear] at h
  exact hRbil_not c (Φ' ∘ phaseSpaceSignFlipRight (Fin 1)) h

end SesquilinearWitnesses

end Papers.arxiv_2505_03218

end
end
