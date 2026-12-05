module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2510_22308.Ginibre
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing

import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Classical Gaussian and Laguerre Matrix Ensembles and Isserlis–Wick Theorem

Formalization of the Gaussian orthogonal (GOE), Gaussian unitary (GUE), Laguerre orthogonal (LOE),
and Laguerre unitary (LUE) ensembles, their symmetry and positivity properties, entry means and
covariances, and the Isserlis–Wick theorem and entry-product moment expansions from Section 1.1
of Rahman, Munoz George, and Mingo (`arXiv:2510.22308`, 2025-10-25).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- **GOE, GUE, LOE, and LUE Ensembles (Definition 1)**:
  `goeMeasure`, `gueMeasure`, `loeMeasure`, `lueMeasure`, along with `IsProbabilityMeasure`
  instances, `ae_*` symmetry and positive semidefiniteness lemmas, and `Integrable` lemmas for
  entry products and trace powers (`integrable_trace_pow_goe`, `integrable_trace_pow_gue`,
  `integrable_trace_pow_loe`, `integrable_trace_pow_lue`).
- **GOE and GUE Entry Covariances**:
  `integral_goe_entry`, `integral_goe_entry_mul`, `integral_gue_entry`, `integral_gue_entry_mul`.
- **Isserlis–Wick Theorem & Ensemble Entry-Product Expansions (Theorem 1)**:
  `sum_isPairing_pairBlockWeight_eq_sum_perfectMatching`,
  `prod_pairBlockWeight_toFinpartition_eq_prod_filter_lt`,
  `sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt`,
  `isserlis_multivariateGaussian_zero_of_odd`, `isserlis_multivariateGaussian_zero_pairing`,
  `isserlis_multivariateGaussian_zero_perfectMatching`,
  `isserlis_hasLaw_multivariateGaussian_zero_of_odd`,
  `isserlis_hasLaw_multivariateGaussian_zero_perfectMatching`,
  `isserlis_linForm_stdRealGaussianPi_of_odd`, `isserlis_linForm_stdRealGaussianPi_pairing`,
  `isserlis_linForm_stdRealGaussianPi_perfectMatching`, `integral_prod_realGinibre_entry`,
  `integral_prod_complexGinibre_entry_mul_conj`, `integral_prod_gue_entry_of_odd`,
  `integral_prod_gue_entry_pairing`, `integral_prod_gue_entry`, `integral_prod_gue_entry_rotate`,
  `integral_prod_goe_entry_of_odd`, `integral_prod_goe_entry_pairing`, `integral_prod_goe_entry`,
  `integral_prod_goe_entry_rotate`, `integral_prod_lue_entry`, `integral_prod_lue_entry_rotate`,
  `integral_prod_loe_entry`, `integral_prod_loe_entry_rotate`.
- **Non-vacuity witnesses (`M = 2, N = 2`)**:
  `integral_goe_fin_two_cov_diag`, `integral_goe_fin_two_cov_offDiag`,
  `integral_gue_fin_two_cov_ne_zero`, `integral_loe_fin_two_entry`, `integral_lue_fin_two_entry`.

## Source correspondence

- `AnnularPairings.tex`, Section 1.1:
  - Definition 1 (`GOE, GUE, LOE, and LUE`, lines 117–123).
  - Theorem 1 (`Isserlis--Wick`, lines 131–137), `\eqref{eq3}`–`\eqref{eq6}` (lines 143–158),
    and GOE/LUE/LOE entry-product expansions (lines 199–254).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_22308

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder Kronecker Matrix NNReal

private lemma isClosed_transpose_eq_self {N : ℕ} {𝕜 : Type*} [TopologicalSpace 𝕜] [T2Space 𝕜] :
    IsClosed {H : Matrix (Fin N) (Fin N) 𝕜 | Hᵀ = H} := by
  have heq : {H : Matrix (Fin N) (Fin N) 𝕜 | Hᵀ = H} =
      ⋂ i : Fin N, ⋂ j : Fin N, {H : Matrix (Fin N) (Fin N) 𝕜 | H j i = H i j} := by
    ext H
    simp [← Matrix.ext_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))

private lemma isClosed_conjTranspose_eq_self (N : ℕ) :
    IsClosed {H : Matrix (Fin N) (Fin N) ℂ | Hᴴ = H} := by
  have heq : {H : Matrix (Fin N) (Fin N) ℂ | Hᴴ = H} =
      ⋂ i : Fin N, ⋂ j : Fin N, {H : Matrix (Fin N) (Fin N) ℂ | star (H j i) = H i j} := by
    ext H
    simp [← Matrix.ext_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_matrix_apply {M N 𝕜 : Type*} [TopologicalSpace 𝕜] (i : M) (j : N) :
    Continuous (fun A : Matrix M N 𝕜 ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_sum_finset {X α M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset α) (f : α → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isClosed_posSemidef_real (N : ℕ) :
    IsClosed {W : Matrix (Fin N) (Fin N) ℝ | W.PosSemidef} := by
  classical
  have heq : {W : Matrix (Fin N) (Fin N) ℝ | W.PosSemidef} =
      {W : Matrix (Fin N) (Fin N) ℝ | Wᵀ = W} ∩
        ⋂ x : Fin N →₀ ℝ,
          {W : Matrix (Fin N) (Fin N) ℝ |
            0 ≤ ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * W i j * x j} := by
    ext W
    simp [Matrix.PosSemidef, Matrix.IsHermitian, Finsupp.sum]
  rw [heq]
  refine isClosed_transpose_eq_self.inter (isClosed_iInter fun x ↦ ?_)
  refine isClosed_Ici.preimage
    (f := fun W : Matrix (Fin N) (Fin N) ℝ ↦
      ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * W i j * x j)
    ?_
  refine continuous_sum_finset _ _ fun i _ ↦ continuous_sum_finset _ _ fun j _ ↦ ?_
  exact (continuous_const.mul (continuous_matrix_apply i j)).mul continuous_const

private lemma isClosed_posSemidef_complex (N : ℕ) :
    IsClosed {W : Matrix (Fin N) (Fin N) ℂ | W.PosSemidef} := by
  classical
  have heq : {W : Matrix (Fin N) (Fin N) ℂ | W.PosSemidef} =
      {W : Matrix (Fin N) (Fin N) ℂ | Wᴴ = W} ∩
        ⋂ x : Fin N →₀ ℂ,
          {W : Matrix (Fin N) (Fin N) ℂ |
            0 ≤ (∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * W i j * x j).re ∧
            0 = (∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * W i j * x j).im} := by
    ext W
    simp [Matrix.PosSemidef, Matrix.IsHermitian, Complex.nonneg_iff, Finsupp.sum]
  rw [heq]
  refine (isClosed_conjTranspose_eq_self N).inter (isClosed_iInter fun x ↦ ?_)
  have hcont : Continuous (fun W : Matrix (Fin N) (Fin N) ℂ ↦
      ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * W i j * x j) := by
    refine continuous_sum_finset _ _ fun i _ ↦ continuous_sum_finset _ _ fun j _ ↦ ?_
    exact (continuous_const.mul (continuous_matrix_apply i j)).mul continuous_const
  exact (isClosed_Ici.preimage (Complex.continuous_re.comp hcont)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))

private lemma measurable_goeTransform (N : ℕ) :
    Measurable (fun G : Matrix (Fin N) (Fin N) ℝ ↦ (1 / 2 : ℝ) • (Gᵀ + G)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)

private lemma measurable_gueTransform (N : ℕ) :
    Measurable (fun G : Matrix (Fin N) (Fin N) ℂ ↦ (1 / 2 : ℂ) • (Gᴴ + G)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_const.mul
      ((continuous_star.measurable.comp Matrix.measurable_apply).add Matrix.measurable_apply)

private lemma measurable_loeTransform (M N : ℕ) :
    Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ Gᵀ * G) := by
  refine measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    Matrix.measurable_apply.mul Matrix.measurable_apply

private lemma measurable_lueTransform (M N : ℕ) :
    Measurable (fun G : Matrix (Fin M) (Fin N) ℂ ↦ Gᴴ * G) := by
  refine measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply

/-! ### 1. GOE, GUE, LOE, and LUE Ensembles (Definition 1) -/

section Ensembles

/-- The `N × N` **Gaussian orthogonal ensemble (GOE)** on `Matrix (Fin N) (Fin N) ℝ`,
defined as the pushforward of `realGinibreMeasure N N` under `G ↦ (1 / 2 : ℝ) • (Gᵀ + G)`. -/
noncomputable def goeMeasure (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℝ) :=
  (realGinibreMeasure N N).map fun G ↦ (1 / 2 : ℝ) • (Gᵀ + G)

theorem goeMeasure_def (N : ℕ) :
    goeMeasure N = (realGinibreMeasure N N).map fun G ↦ (1 / 2 : ℝ) • (Gᵀ + G) :=
  rfl

/-- `goeMeasure N` is a probability measure. -/
instance instIsProbabilityMeasureGoeMeasure (N : ℕ) : IsProbabilityMeasure (goeMeasure N) := by
  rw [goeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_goeTransform N).aemeasurable).mpr
    inferInstance

/-- Almost every GOE matrix is symmetric (`Hᵀ = H`). -/
theorem ae_transpose_goeMeasure (N : ℕ) :
    ∀ᵐ H : Matrix (Fin N) (Fin N) ℝ ∂(goeMeasure N), Hᵀ = H := by
  rw [goeMeasure_def]
  refine (ae_map_iff (measurable_goeTransform N).aemeasurable
    isClosed_transpose_eq_self.measurableSet).mpr (ae_of_all _ fun G ↦ ?_)
  simp [Matrix.transpose_smul, Matrix.transpose_add, add_comm]

/-- The `N × N` **Gaussian unitary ensemble (GUE)** on `Matrix (Fin N) (Fin N) ℂ`,
defined as the pushforward of `complexGinibreMeasure N N` under `G ↦ (1 / 2 : ℂ) • (Gᴴ + G)`. -/
noncomputable def gueMeasure (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (complexGinibreMeasure N N).map fun G ↦ (1 / 2 : ℂ) • (Gᴴ + G)

theorem gueMeasure_def (N : ℕ) :
    gueMeasure N = (complexGinibreMeasure N N).map fun G ↦ (1 / 2 : ℂ) • (Gᴴ + G) :=
  rfl

/-- `gueMeasure N` is a probability measure. -/
instance instIsProbabilityMeasureGueMeasure (N : ℕ) : IsProbabilityMeasure (gueMeasure N) := by
  rw [gueMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_gueTransform N).aemeasurable).mpr
    inferInstance

/-- Almost every GUE matrix is Hermitian (`Hᴴ = H`). -/
theorem ae_conjTranspose_gueMeasure (N : ℕ) :
    ∀ᵐ H : Matrix (Fin N) (Fin N) ℂ ∂(gueMeasure N), Hᴴ = H := by
  rw [gueMeasure_def]
  refine (ae_map_iff (measurable_gueTransform N).aemeasurable
    (isClosed_conjTranspose_eq_self N).measurableSet).mpr (ae_of_all _ fun G ↦ ?_)
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

/-- The `(M, N)` **Laguerre orthogonal ensemble (LOE)** on `Matrix (Fin N) (Fin N) ℝ`,
defined as the pushforward of `realGinibreMeasure M N` under `G ↦ Gᵀ * G`. -/
noncomputable def loeMeasure (M N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℝ) :=
  (realGinibreMeasure M N).map fun G ↦ Gᵀ * G

theorem loeMeasure_def (M N : ℕ) :
    loeMeasure M N = (realGinibreMeasure M N).map fun G ↦ Gᵀ * G :=
  rfl

/-- `loeMeasure M N` is a probability measure. -/
instance instIsProbabilityMeasureLoeMeasure (M N : ℕ) : IsProbabilityMeasure (loeMeasure M N) := by
  rw [loeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_loeTransform M N).aemeasurable).mpr
    inferInstance

/-- Almost every LOE matrix is symmetric (`Wᵀ = W`). -/
theorem ae_transpose_loeMeasure (M N : ℕ) :
    ∀ᵐ W : Matrix (Fin N) (Fin N) ℝ ∂(loeMeasure M N), Wᵀ = W := by
  rw [loeMeasure_def]
  refine (ae_map_iff (measurable_loeTransform M N).aemeasurable
    isClosed_transpose_eq_self.measurableSet).mpr (ae_of_all _ fun G ↦ ?_)
  simp [Matrix.transpose_mul]

/-- Almost every LOE matrix is positive semidefinite. -/
theorem ae_posSemidef_loeMeasure (M N : ℕ) :
    ∀ᵐ W : Matrix (Fin N) (Fin N) ℝ ∂(loeMeasure M N), W.PosSemidef := by
  rw [loeMeasure_def]
  refine (ae_map_iff (measurable_loeTransform M N).aemeasurable
    (isClosed_posSemidef_real N).measurableSet).mpr (ae_of_all _ fun G ↦ ?_)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self G

/-- The `(M, N)` **Laguerre unitary ensemble (LUE)** on `Matrix (Fin N) (Fin N) ℂ`,
defined as the pushforward of `complexGinibreMeasure M N` under `G ↦ Gᴴ * G`. -/
noncomputable def lueMeasure (M N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (complexGinibreMeasure M N).map fun G ↦ Gᴴ * G

theorem lueMeasure_def (M N : ℕ) :
    lueMeasure M N = (complexGinibreMeasure M N).map fun G ↦ Gᴴ * G :=
  rfl

/-- `lueMeasure M N` is a probability measure. -/
instance instIsProbabilityMeasureLueMeasure (M N : ℕ) : IsProbabilityMeasure (lueMeasure M N) := by
  rw [lueMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_lueTransform M N).aemeasurable).mpr
    inferInstance

/-- Almost every LUE matrix is Hermitian (`Wᴴ = W`). -/
theorem ae_conjTranspose_lueMeasure (M N : ℕ) :
    ∀ᵐ W : Matrix (Fin N) (Fin N) ℂ ∂(lueMeasure M N), Wᴴ = W := by
  rw [lueMeasure_def]
  refine (ae_map_iff (measurable_lueTransform M N).aemeasurable
    (isClosed_conjTranspose_eq_self N).measurableSet).mpr (ae_of_all _ fun G ↦ ?_)
  simp [Matrix.conjTranspose_mul]

/-- Almost every LUE matrix is positive semidefinite. -/
theorem ae_posSemidef_lueMeasure (M N : ℕ) :
    ∀ᵐ W : Matrix (Fin N) (Fin N) ℂ ∂(lueMeasure M N), W.PosSemidef := by
  rw [lueMeasure_def]
  exact (ae_map_iff (measurable_lueTransform M N).aemeasurable
    (isClosed_posSemidef_complex N).measurableSet).mpr
    (ae_of_all _ fun G ↦ Matrix.posSemidef_conjTranspose_mul_self G)

end Ensembles

/-! ### 2. Integrability of Entry Products and Trace Powers -/

section Integrability

private lemma goe_entry_eq_linForm (N : ℕ) (G : Matrix (Fin N) (Fin N) ℝ)
    {α : Type*} (r c : α → Fin N) (u : α) :
    (((1 / 2 : ℝ) * (G (c u) (r u) + G (r u) (c u)) : ℝ) : ℂ) =
      ∑ k : Fin (N * N),
        ((if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) +
          (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) *
          ((Real.sqrt 2 * G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 : ℝ) : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hterm (p : Fin N × Fin N) :
      (∑ k : Fin (N * N),
        (if k = finProdFinEquiv p then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          ((Real.sqrt 2 * G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 : ℝ) : ℂ)) =
        ((1 / 2 : ℝ) * G p.1 p.2 : ℂ) := by
    rw [Finset.sum_eq_single (finProdFinEquiv p)]
    · simp only [↓reduceIte, Equiv.symm_apply_apply, Complex.ofReal_mul]
      push_cast
      field_simp [hs2]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [add_mul, Finset.sum_add_distrib, hterm (r u, c u), hterm (c u, r u)]
  push_cast
  ring

/-- Every finite product of matrix entries is integrable under `goeMeasure N`. -/
theorem integrable_prod_goe_entry {α : Type*} (N : ℕ) (s : Finset α) (r c : α → Fin N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℝ ↦ ∏ u ∈ s, H (r u) (c u)) (goeMeasure N) := by
  rw [goeMeasure_def, integrable_map_measure
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).aestronglyMeasurable
    (measurable_goeTransform N).aemeasurable]
  let coeff : α → Fin (N * N) → ℂ := fun u k ↦
    (if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) +
      (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)
  have hint_c : Integrable (fun G : Matrix (Fin N) (Fin N) ℝ ↦
      ∏ u ∈ s, ∑ k : Fin (N * N),
        coeff u k * ((Real.sqrt 2 * G (finProdFinEquiv.symm k).1
          (finProdFinEquiv.symm k).2 : ℝ) : ℂ)) (realGinibreMeasure N N) :=
    (hasLaw_stdRealGaussianPi_realGinibre N N).integrable_comp
      (integrable_prod_finset_linForm_stdRealGaussianPi s coeff)
  refine hint_c.re.congr (ae_of_all _ fun G ↦ ?_)
  have hcast : (∏ u ∈ s, ∑ k : Fin (N * N),
      coeff u k * ((Real.sqrt 2 * G (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2 : ℝ) : ℂ)) =
      (((∏ u ∈ s, ((1 / 2 : ℝ) • (Gᵀ + G)) (r u) (c u) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simpa [coeff, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul] using
      (goe_entry_eq_linForm N G r c u).symm
  dsimp only [Function.comp_def]
  rw [hcast]
  exact Complex.ofReal_re _

/-- Every entry of `goeMeasure N` is integrable. -/
theorem integrable_goe_entry (N : ℕ) (i j : Fin N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℝ ↦ H i j) (goeMeasure N) := by
  simpa using integrable_prod_goe_entry N ({()} : Finset Unit) (fun _ ↦ i) (fun _ ↦ j)

/-- Every product of two entries of `goeMeasure N` is integrable. -/
theorem integrable_mul_goe_entry (N : ℕ) (i j k l : Fin N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℝ ↦ H i j * H k l) (goeMeasure N) := by
  have h := integrable_prod_goe_entry N (Finset.univ : Finset Bool)
    (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- For every `n : ℕ`, `H ↦ (H ^ n).trace` is integrable under `goeMeasure N`. -/
theorem integrable_trace_pow_goe (N n : ℕ) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℝ ↦ (H ^ n).trace) (goeMeasure N) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp_rw [Matrix.trace_pow_eq_sum_prod _ hn]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      integrable_prod_goe_entry N Finset.univ w (fun t ↦ w (finRotate n t))

private lemma gue_entry_eq_linForm (N : ℕ) (G : Matrix (Fin N) (Fin N) ℂ)
    {α : Type*} (r c : α → Fin N) (u : α) :
    ((1 / 2 : ℂ) • (Gᴴ + G)) (r u) (c u) =
      ∑ k : Fin (2 * (N * N)),
        ((1 / 2 : ℂ) * (star (complexEntryCoeff N N (c u, r u) k) +
          complexEntryCoeff N N (r u, c u) k)) *
          (realCoordsOfComplexMatrix N N G k : ℂ) := by
  have h1 := complexMatrix_entry_eq_linForm N N G (fun _ : Fin 1 ↦ r u) (fun _ : Fin 1 ↦ c u) 0
  have h2 := complexMatrix_star_entry_eq_linForm N N G (fun _ : Fin 1 ↦ c u)
    (fun _ : Fin 1 ↦ r u) 0
  rw [linForm_apply] at h1 h2
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  rw [h1, h2]
  simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]

/-- Every finite product of matrix entries is integrable under `gueMeasure N`. -/
theorem integrable_prod_gue_entry {α : Type*} (N : ℕ) (s : Finset α) (r c : α → Fin N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℂ ↦ ∏ u ∈ s, H (r u) (c u)) (gueMeasure N) := by
  rw [gueMeasure_def, integrable_map_measure
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).aestronglyMeasurable
    (measurable_gueTransform N).aemeasurable]
  let coeff : α → Fin (2 * (N * N)) → ℂ := fun u k ↦
    (1 / 2 : ℂ) * (star (complexEntryCoeff N N (c u, r u) k) +
      complexEntryCoeff N N (r u, c u) k)
  have hrew : (fun G : Matrix (Fin N) (Fin N) ℂ ↦
      ∏ u ∈ s, ((1 / 2 : ℂ) • (Gᴴ + G)) (r u) (c u)) =
      fun G ↦ ∏ u ∈ s, ∑ k : Fin (2 * (N * N)),
        coeff u k * (realCoordsOfComplexMatrix N N G k : ℂ) := by
    ext G
    exact Finset.prod_congr rfl fun u _ ↦ gue_entry_eq_linForm N G r c u
  dsimp only [Function.comp_def]
  rw [hrew]
  exact (hasLaw_stdRealGaussianPi_complexGinibre N N).integrable_comp
    (integrable_prod_finset_linForm_stdRealGaussianPi s coeff)

/-- Every entry of `gueMeasure N` is integrable. -/
theorem integrable_gue_entry (N : ℕ) (i j : Fin N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℂ ↦ H i j) (gueMeasure N) := by
  simpa using integrable_prod_gue_entry N ({()} : Finset Unit) (fun _ ↦ i) (fun _ ↦ j)

/-- Every product of two entries of `gueMeasure N` is integrable. -/
theorem integrable_mul_gue_entry (N : ℕ) (i j k l : Fin N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℂ ↦ H i j * H k l) (gueMeasure N) := by
  have h := integrable_prod_gue_entry N (Finset.univ : Finset Bool)
    (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- For every `n : ℕ`, `H ↦ (H ^ n).trace` is integrable under `gueMeasure N`. -/
theorem integrable_trace_pow_gue (N n : ℕ) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℂ ↦ (H ^ n).trace) (gueMeasure N) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp_rw [Matrix.trace_pow_eq_sum_prod _ hn]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      integrable_prod_gue_entry N Finset.univ w (fun t ↦ w (finRotate n t))

/-- Every finite product of matrix entries is integrable under `loeMeasure M N`. -/
theorem integrable_prod_loe_entry {α : Type*} (M N : ℕ) (s : Finset α) (r c : α → Fin N) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℝ ↦ ∏ u ∈ s, W (r u) (c u))
      (loeMeasure M N) := by
  classical
  rw [loeMeasure_def, integrable_map_measure
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).aestronglyMeasurable
    (measurable_loeTransform M N).aemeasurable]
  have hexp : (fun G : Matrix (Fin M) (Fin N) ℝ ↦ ∏ u ∈ s, (Gᵀ * G) (r u) (c u)) =
      fun G ↦ ∑ j : s → Fin M,
        ∏ u : s, (G (j u) (r u.1) * G (j u) (c u.1)) := by
    ext G
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.prod_coe_sort s (fun u ↦ ∑ k : Fin M, G k (r u) * G k (c u)),
      Fintype.prod_sum]
  dsimp only [Function.comp_def]
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hprod : (fun G : Matrix (Fin M) (Fin N) ℝ ↦ ∏ u : s, G (j u) (r u.1) * G (j u) (c u.1)) =
      fun G ↦ ∏ z ∈ (Finset.univ : Finset (s ⊕ s)),
        G (Sum.elim (fun u ↦ j u) (fun u ↦ j u) z)
          (Sum.elim (fun u ↦ r u.1) (fun u ↦ c u.1) z) := by
    ext G
    rw [Finset.prod_mul_distrib, Fintype.prod_sum_type]
    simp
  rw [hprod]
  exact integrable_prod_realGinibre_entry M N Finset.univ _ _

/-- Every entry of `loeMeasure M N` is integrable. -/
theorem integrable_loe_entry (M N : ℕ) (i j : Fin N) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℝ ↦ W i j) (loeMeasure M N) := by
  simpa using integrable_prod_loe_entry M N ({()} : Finset Unit) (fun _ ↦ i) (fun _ ↦ j)

/-- Every product of two entries of `loeMeasure M N` is integrable. -/
theorem integrable_mul_loe_entry (M N : ℕ) (i j k l : Fin N) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℝ ↦ W i j * W k l) (loeMeasure M N) := by
  have h := integrable_prod_loe_entry M N (Finset.univ : Finset Bool)
    (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- For every `n : ℕ`, `W ↦ (W ^ n).trace` is integrable under `loeMeasure M N`. -/
theorem integrable_trace_pow_loe (M N n : ℕ) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℝ ↦ (W ^ n).trace) (loeMeasure M N) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp_rw [Matrix.trace_pow_eq_sum_prod _ hn]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      integrable_prod_loe_entry M N Finset.univ w (fun t ↦ w (finRotate n t))

/-- Every finite product of matrix entries is integrable under `lueMeasure M N`. -/
theorem integrable_prod_lue_entry {α : Type*} (M N : ℕ) (s : Finset α) (r c : α → Fin N) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℂ ↦ ∏ u ∈ s, W (r u) (c u))
      (lueMeasure M N) := by
  classical
  rw [lueMeasure_def, integrable_map_measure
    (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply).aestronglyMeasurable
    (measurable_lueTransform M N).aemeasurable]
  have hexp : (fun G : Matrix (Fin M) (Fin N) ℂ ↦ ∏ u ∈ s, (Gᴴ * G) (r u) (c u)) =
      fun G ↦ ∑ j : s → Fin M,
        ∏ u : s, (star (G (j u) (r u.1)) * G (j u) (c u.1)) := by
    ext G
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Finset.prod_coe_sort s (fun u ↦ ∑ k : Fin M, star (G k (r u)) * G k (c u)),
      Fintype.prod_sum]
  dsimp only [Function.comp_def]
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hprod : (fun G : Matrix (Fin M) (Fin N) ℂ ↦
        ∏ u : s, star (G (j u) (r u.1)) * G (j u) (c u.1)) =
      fun G ↦ ∏ z ∈ (Finset.univ : Finset (s ⊕ s)),
        if Sum.elim (fun _ ↦ true) (fun _ ↦ false) z then
          star (G (Sum.elim (fun u ↦ j u) (fun u ↦ j u) z)
            (Sum.elim (fun u ↦ r u.1) (fun u ↦ c u.1) z))
        else
          G (Sum.elim (fun u ↦ j u) (fun u ↦ j u) z)
            (Sum.elim (fun u ↦ r u.1) (fun u ↦ c u.1) z) := by
    ext G
    rw [Finset.prod_mul_distrib, Fintype.prod_sum_type]
    simp
  rw [hprod]
  exact integrable_prod_complexGinibre_entry M N Finset.univ _ _ _

/-- Every entry of `lueMeasure M N` is integrable. -/
theorem integrable_lue_entry (M N : ℕ) (i j : Fin N) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℂ ↦ W i j) (lueMeasure M N) := by
  simpa using integrable_prod_lue_entry M N ({()} : Finset Unit) (fun _ ↦ i) (fun _ ↦ j)

/-- Every product of two entries of `lueMeasure M N` is integrable. -/
theorem integrable_mul_lue_entry (M N : ℕ) (i j k l : Fin N) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℂ ↦ W i j * W k l) (lueMeasure M N) := by
  have h := integrable_prod_lue_entry M N (Finset.univ : Finset Bool)
    (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- For every `n : ℕ`, `W ↦ (W ^ n).trace` is integrable under `lueMeasure M N`. -/
theorem integrable_trace_pow_lue (M N n : ℕ) :
    Integrable (fun W : Matrix (Fin N) (Fin N) ℂ ↦ (W ^ n).trace) (lueMeasure M N) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp_rw [Matrix.trace_pow_eq_sum_prod _ hn]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      integrable_prod_lue_entry M N Finset.univ w (fun t ↦ w (finRotate n t))

end Integrability

/-! ### 3. GOE and GUE Entry Means and Covariances (Remark 1 & `\eqref{eq4}`) -/

section Remark1

/-- Every entry of a GOE matrix has mean `0`. -/
@[simp]
theorem integral_goe_entry (N : ℕ) (i j : Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℝ, H i j ∂(goeMeasure N) = 0 := by
  rw [goeMeasure_def, integral_map (measurable_goeTransform N).aemeasurable
    Matrix.measurable_apply.aestronglyMeasurable]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    integral_const_mul]
  rw [integral_add (integrable_realGinibre_entry N N j i) (integrable_realGinibre_entry N N i j),
    integral_realGinibre_entry, integral_realGinibre_entry]
  norm_num

/-- Every entry of a GUE matrix has mean `0`. -/
@[simp]
theorem integral_gue_entry (N : ℕ) (i j : Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ, H i j ∂(gueMeasure N) = 0 := by
  rw [gueMeasure_def, integral_map (measurable_gueTransform N).aemeasurable
    Matrix.measurable_apply.aestronglyMeasurable]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    integral_const_mul]
  have hconj : Integrable (fun G : Matrix (Fin N) (Fin N) ℂ ↦ star (G j i))
      (complexGinibreMeasure N N) := by
    simpa using integrable_prod_complexGinibre_entry N N ({()} : Finset Unit)
      (fun _ ↦ true) (fun _ ↦ j) (fun _ ↦ i)
  rw [integral_add hconj (integrable_complexGinibre_entry N N i j),
    RCLike.star_def, integral_conj, integral_complexGinibre_entry,
    integral_complexGinibre_entry]
  simp

/-- **GOE entry covariance** (Section 1.1):
`∫ H, H i j * H k l ∂(goeMeasure N)` equals
`(1 / 4 : ℝ) * ((if i = l ∧ j = k then 1 else 0) + (if i = k ∧ j = l then 1 else 0))`. -/
theorem integral_goe_entry_mul (N : ℕ) (i j k l : Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℝ, H i j * H k l ∂(goeMeasure N) =
      (1 / 4 : ℝ) * ((if i = l ∧ j = k then 1 else 0) + (if i = k ∧ j = l then 1 else 0)) := by
  have hm : Measurable (fun H : Matrix (Fin N) (Fin N) ℝ ↦ H i j * H k l) :=
    Matrix.measurable_apply.mul Matrix.measurable_apply
  rw [goeMeasure_def, integral_map (measurable_goeTransform N).aemeasurable hm.aestronglyMeasurable]
  have hexp : (fun G : Matrix (Fin N) (Fin N) ℝ ↦
      ((1 / 2 : ℝ) • (Gᵀ + G)) i j * ((1 / 2 : ℝ) • (Gᵀ + G)) k l) =
      fun G ↦ (1 / 4 : ℝ) * (G j i * G l k + G j i * G k l + (G i j * G l k + G i j * G k l)) := by
    ext G
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hexp, integral_const_mul]
  have h1 := integrable_mul_realGinibre_entry N N j l i k
  have h2 := integrable_mul_realGinibre_entry N N j k i l
  have h3 := integrable_mul_realGinibre_entry N N i l j k
  have h4 := integrable_mul_realGinibre_entry N N i k j l
  have hint :
      ∫ a : Matrix (Fin N) (Fin N) ℝ,
          (a j i * a l k + a j i * a k l + (a i j * a l k + a i j * a k l))
          ∂(realGinibreMeasure N N) =
        ((∫ G : Matrix (Fin N) (Fin N) ℝ, G j i * G l k ∂(realGinibreMeasure N N) +
          ∫ G : Matrix (Fin N) (Fin N) ℝ, G j i * G k l ∂(realGinibreMeasure N N)) +
         (∫ G : Matrix (Fin N) (Fin N) ℝ, G i j * G l k ∂(realGinibreMeasure N N) +
          ∫ G : Matrix (Fin N) (Fin N) ℝ, G i j * G k l ∂(realGinibreMeasure N N))) :=
    (integral_add (h1.add h2) (h3.add h4)).trans
      (congrArg₂ (· + ·) (integral_add h1 h2) (integral_add h3 h4))
  rw [hint, integral_realGinibre_entry_mul, integral_realGinibre_entry_mul,
    integral_realGinibre_entry_mul, integral_realGinibre_entry_mul]
  simp only [Prod.mk.injEq]
  split_ifs <;> first | tauto | norm_num

/-- **GUE entry covariance (`\eqref{eq4}`)**:
`∫ H, H i j * H k l ∂(gueMeasure N) = (1 / 2 : ℂ) * (if i = l ∧ j = k then 1 else 0)`. -/
theorem integral_gue_entry_mul (N : ℕ) (i j k l : Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ, H i j * H k l ∂(gueMeasure N) =
      (1 / 2 : ℂ) * (if i = l ∧ j = k then 1 else 0) := by
  have hm : Measurable (fun H : Matrix (Fin N) (Fin N) ℂ ↦ H i j * H k l) :=
    Matrix.measurable_apply.mul Matrix.measurable_apply
  rw [gueMeasure_def, integral_map (measurable_gueTransform N).aemeasurable hm.aestronglyMeasurable]
  have hexp : (fun G : Matrix (Fin N) (Fin N) ℂ ↦
      ((1 / 2 : ℂ) • (Gᴴ + G)) i j * ((1 / 2 : ℂ) • (Gᴴ + G)) k l) =
      fun G ↦ (1 / 4 : ℂ) * (star (G j i * G l k) + star (G j i) * G k l +
        (G i j * star (G l k) + G i j * G k l)) := by
    ext G
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      star_mul']
    ring
  rw [hexp, integral_const_mul]
  have h1 : Integrable (fun G : Matrix (Fin N) (Fin N) ℂ ↦ star (G j i * G l k))
      (complexGinibreMeasure N N) := by
    simpa [Fintype.prod_bool, star_mul', mul_comm] using integrable_prod_complexGinibre_entry N N
      (Finset.univ : Finset Bool) (fun _ ↦ true) (fun b ↦ if b then j else l)
      (fun b ↦ if b then i else k)
  have h2 : Integrable (fun G : Matrix (Fin N) (Fin N) ℂ ↦ star (G j i) * G k l)
      (complexGinibreMeasure N N) := by
    have hcomm : (fun G : Matrix (Fin N) (Fin N) ℂ ↦ star (G j i) * G k l) =
        fun G ↦ G k l * star (G j i) :=
      funext fun G ↦ mul_comm _ _
    rw [hcomm]
    exact integrable_mul_star_complexGinibre_entry N N k j l i
  have h3 := integrable_mul_star_complexGinibre_entry N N i l j k
  have h4 := integrable_mul_complexGinibre_entry N N i k j l
  have hint :
      ∫ a : Matrix (Fin N) (Fin N) ℂ,
          (star (a j i * a l k) + star (a j i) * a k l +
            (a i j * star (a l k) + a i j * a k l)) ∂(complexGinibreMeasure N N) =
        ((∫ G : Matrix (Fin N) (Fin N) ℂ, star (G j i * G l k) ∂(complexGinibreMeasure N N) +
          ∫ G : Matrix (Fin N) (Fin N) ℂ, star (G j i) * G k l ∂(complexGinibreMeasure N N)) +
         (∫ G : Matrix (Fin N) (Fin N) ℂ, G i j * star (G l k) ∂(complexGinibreMeasure N N) +
          ∫ G : Matrix (Fin N) (Fin N) ℂ, G i j * G k l ∂(complexGinibreMeasure N N))) :=
    (integral_add (h1.add h2) (h3.add h4)).trans
      (congrArg₂ (· + ·) (integral_add h1 h2) (integral_add h3 h4))
  rw [hint, RCLike.star_def, integral_conj, integral_complexGinibre_entry_mul, map_zero,
    ← RCLike.star_def, integral_star_mul_complexGinibre_entry,
    integral_complexGinibre_entry_mul_star, integral_complexGinibre_entry_mul]
  simp only [Prod.mk.injEq, zero_add, add_zero]
  split_ifs <;> first | tauto | norm_num

end Remark1

/-! ### 4. Isserlis–Wick Theorem and Ensemble Entry-Product Expansions (Theorem 1) -/

section IsserlisWick

/-- Reindexing a pair-partition sum of `pairBlockWeight K B` over `Finpartition.IsPairing` to a sum
over fixed-point-free involutions `TauCeti.PerfectMatching α` (`{π : Equiv.Perm α //
TauCeti.IsPerfectMatching π}`). -/
theorem sum_isPairing_pairBlockWeight_eq_sum_perfectMatching {α 𝕂 : Type*}
    [Fintype α] [DecidableEq α] [Field 𝕂] (K : α → α → 𝕂) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset α) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) =
      ∑ π : TauCeti.PerfectMatching α, ∏ B ∈ π.toFinpartition.parts, pairBlockWeight K B := by
  have hsub :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset α) ↦ P.IsPairing),
          ∏ B ∈ P.parts, pairBlockWeight K B) =
        ∑ P : {P : Finpartition (Finset.univ : Finset α) // P.IsPairing},
          ∏ B ∈ P.1.parts, pairBlockWeight K B :=
    Finset.sum_subtype (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset α) ↦
      P.IsPairing) (fun P ↦ by simp) (fun P ↦ ∏ B ∈ P.parts, pairBlockWeight K B)
  rw [hsub]
  symm
  refine Fintype.sum_equiv (TauCeti.PerfectMatching.pairingEquiv (α := α)) _ _ fun π ↦ ?_
  simp

/-- For a symmetric kernel `K` on a linearly ordered finite type `α`, the block product
`∏ B ∈ π.toFinpartition.parts, pairBlockWeight K B` equals the ordered-pair product
`∏ u ∈ Finset.univ.filter (fun u : α ↦ u < π.1 u), K u (π.1 u)`. -/
theorem prod_pairBlockWeight_toFinpartition_eq_prod_filter_lt {α 𝕂 : Type*}
    [Fintype α] [LinearOrder α] [Field 𝕂] [CharZero 𝕂]
    {K : α → α → 𝕂} (hK : ∀ u v : α, K u v = K v u) (π : TauCeti.PerfectMatching α) :
    ∏ B ∈ π.toFinpartition.parts, pairBlockWeight K B =
      ∏ u ∈ Finset.univ.filter (fun u : α ↦ u < π.1 u), K u (π.1 u) := by
  symm
  refine Finset.prod_bij (fun u _ ↦ ({u, π.1 u} : Finset α)) ?_ ?_ ?_ ?_
  · intro u _
    rw [← TauCeti.PerfectMatching.part_toFinpartition π u]
    exact π.toFinpartition.part_mem.mpr (Finset.mem_univ u)
  · intro u hu v hv heq
    have hu_lt : u < π.1 u := (Finset.mem_filter.mp hu).2
    have hv_lt : v < π.1 v := (Finset.mem_filter.mp hv).2
    have hmem : u ∈ ({v, π.1 v} : Finset α) := heq ▸ Finset.mem_insert_self u _
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · rfl
    · have huv : u = π.1 v := Finset.mem_singleton.mp hmem'
      have hmem2 : π.1 u ∈ ({v, π.1 v} : Finset α) := heq ▸ by simp
      rcases Finset.mem_insert.mp hmem2 with h1 | h2
      · exfalso
        have hlt1 : u < v := by rwa [← h1]
        have hlt2 : v < u := huv ▸ hv_lt
        exact lt_asymm hlt1 hlt2
      · have hpi : π.1 u = π.1 v := Finset.mem_singleton.mp h2
        exact π.1.injective hpi
  · intro B hB
    obtain ⟨a, haB⟩ := π.toFinpartition.nonempty_of_mem_parts hB
    have hBa : B = {a, π.1 a} := by
      rw [← TauCeti.PerfectMatching.part_toFinpartition π a]
      exact (π.toFinpartition.part_eq_of_mem hB haB).symm
    rcases lt_trichotomy a (π.1 a) with hlt | heq | hgt
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩, hBa.symm⟩
    · exact (π.apply_ne a heq.symm).elim
    · refine ⟨π.1 a, Finset.mem_filter.mpr ⟨Finset.mem_univ (π.1 a), ?_⟩, ?_⟩
      · rwa [π.apply_apply]
      · rw [π.apply_apply, Finset.pair_comm, hBa]
  · intro u hu
    have hu_lt : u < π.1 u := (Finset.mem_filter.mp hu).2
    rw [pairBlockWeight_pair hu_lt.ne (hK u (π.1 u))]

/-- Pair-partition sum of `pairBlockWeight K B` expressed directly over
`TauCeti.PerfectMatching α` using ordered-pair representatives `u < π.1 u`. -/
theorem sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt {α 𝕂 : Type*}
    [Fintype α] [LinearOrder α] [Field 𝕂] [CharZero 𝕂]
    {K : α → α → 𝕂} (hK : ∀ u v : α, K u v = K v u) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset α) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight K B) =
      ∑ π : TauCeti.PerfectMatching α,
        ∏ u ∈ Finset.univ.filter (fun u : α ↦ u < π.1 u), K u (π.1 u) := by
  rw [sum_isPairing_pairBlockWeight_eq_sum_perfectMatching]
  exact Finset.sum_congr rfl fun π _ ↦ prod_pairBlockWeight_toFinpartition_eq_prod_filter_lt hK π

/-- **Theorem 1 (Isserlis–Wick, odd order, multivariate Gaussian)**:
for odd `n`, any `n`-fold coordinate product under `multivariateGaussian 0 S`
has expectation `0`. -/
theorem isserlis_multivariateGaussian_zero_of_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {n : ℕ} (hn : Odd n) (idx : Fin n → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u : Fin n, x (idx u)) ∂(multivariateGaussian 0 S) = 0 :=
  integral_prod_eval_multivariateGaussian_zero_of_odd hS (by simpa using hn) idx

/-- **Theorem 1 (Isserlis–Wick, pair-partition form, multivariate Gaussian)**:
expectation of `∏ u : Fin n, x (idx u)` under `multivariateGaussian 0 S` as a sum over pair
partitions `Finpartition.IsPairing`. -/
theorem isserlis_multivariateGaussian_zero_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {n : ℕ} (idx : Fin n → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u : Fin n, x (idx u)) ∂(multivariateGaussian 0 S) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S (idx u) (idx v)) B :=
  integral_prod_eval_multivariateGaussian_zero hS Finset.univ idx

/-- **Theorem 1 (Isserlis–Wick, involution form, multivariate Gaussian)**:
expectation of `∏ u : Fin n, x (idx u)` under `multivariateGaussian 0 S` as a sum over
fixed-point-free involutions `{π : Equiv.Perm (Fin n) // TauCeti.IsPerfectMatching π}`. -/
theorem isserlis_multivariateGaussian_zero_perfectMatching {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {n : ℕ} (idx : Fin n → ι) :
    ∫ x : EuclideanSpace ℝ ι, (∏ u : Fin n, x (idx u)) ∂(multivariateGaussian 0 S) =
      ∑ π : TauCeti.PerfectMatching (Fin n),
        ∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u), S (idx u) (idx (π.1 u)) := by
  rw [isserlis_multivariateGaussian_zero_pairing hS idx]
  exact sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt
    fun u v ↦ (hS.isHermitian.isSymm.apply (idx u) (idx v)).symm

/-- **Theorem 1 (Isserlis–Wick, odd order, centered Gaussian family)**:
for odd `n`, any `n`-fold product of a centered jointly Gaussian family has expectation `0`. -/
theorem isserlis_hasLaw_multivariateGaussian_zero_of_odd {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {n : ℕ} (hn : Odd n) (idx : Fin n → ι) :
    ∫ ω, (∏ u : Fin n, X (idx u) ω) ∂P = 0 :=
  integral_prod_of_hasLaw_multivariateGaussian_zero_of_odd hX hS (by simpa using hn) idx

/-- **Theorem 1 (Isserlis–Wick, involution form, centered Gaussian family)**:
expectation of `∏ u : Fin n, X (idx u) ω` under a centered jointly Gaussian law decomposes over
`{π : Equiv.Perm (Fin n) // TauCeti.IsPerfectMatching π}` into products of pair covariances
`∫ ω, X (idx u) ω * X (idx (π.1 u)) ω ∂P`. -/
theorem isserlis_hasLaw_multivariateGaussian_zero_perfectMatching {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {n : ℕ} (idx : Fin n → ι) :
    ∫ ω, (∏ u : Fin n, X (idx u) ω) ∂P =
      ∑ π : TauCeti.PerfectMatching (Fin n),
        ∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
          ∫ ω, X (idx u) ω * X (idx (π.1 u)) ω ∂P := by
  rw [integral_prod_of_hasLaw_multivariateGaussian_zero hX hS Finset.univ idx]
  exact sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt
    fun u v ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- **Theorem 1 (Complex-linear Isserlis–Wick, odd order)** over `stdRealGaussianPi r`. -/
theorem isserlis_linForm_stdRealGaussianPi_of_odd {n r : ℕ} (hn : Odd n)
    (c : Fin n → Fin r → ℂ) :
    ∫ g : Fin r → ℝ, (∏ u : Fin n, linForm c u g) ∂(stdRealGaussianPi r) = 0 := by
  simp_rw [linForm_apply]
  rw [integral_prod_finset_linForm_stdRealGaussianPi Finset.univ c,
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (by simpa using Nat.not_even_iff_odd.mpr hn),
    Finset.sum_empty]

/-- **Theorem 1 (Complex-linear Isserlis–Wick, pair-partition form)** over `stdRealGaussianPi r`.
-/
theorem isserlis_linForm_stdRealGaussianPi_pairing {n r : ℕ} (c : Fin n → Fin r → ℂ) :
    ∫ g : Fin r → ℝ, (∏ u : Fin n, linForm c u g) ∂(stdRealGaussianPi r) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (pairCov c) B := by
  simp_rw [linForm_apply]
  exact integral_prod_finset_linForm_stdRealGaussianPi Finset.univ c

/-- **Theorem 1 (Complex-linear Isserlis–Wick, involution form)** over `stdRealGaussianPi r`. -/
theorem isserlis_linForm_stdRealGaussianPi_perfectMatching {n r : ℕ} (c : Fin n → Fin r → ℂ) :
    ∫ g : Fin r → ℝ, (∏ u : Fin n, linForm c u g) ∂(stdRealGaussianPi r) =
      ∑ π : TauCeti.PerfectMatching (Fin n),
        ∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
          ∫ g : Fin r → ℝ, linForm c u g * linForm c (π.1 u) g ∂(stdRealGaussianPi r) := by
  rw [isserlis_linForm_stdRealGaussianPi_pairing,
    sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt
      fun u v ↦ pairCov_comm c u v]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  rw [integral_mul_linForm_stdRealGaussianPi]

private lemma card_filter_lt_perfectMatching {n : ℕ} (π : TauCeti.PerfectMatching (Fin n)) :
    #(Finset.univ.filter fun u : Fin n ↦ u < π.1 u) = n / 2 := by
  have hpart : Finset.univ = (Finset.univ.filter fun u : Fin n ↦ u < π.1 u) ∪
      ((Finset.univ.filter fun u : Fin n ↦ u < π.1 u).image π.1) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, true_and,
      true_iff]
    rcases lt_trichotomy u (π.1 u) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact (π.apply_ne u heq.symm).elim
    · refine Or.inr ⟨π.1 u, ?_, π.apply_apply u⟩
      rwa [π.apply_apply]
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u < π.1 u)
      ((Finset.univ.filter fun u : Fin n ↦ u < π.1 u).image π.1) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu2
    have h1 : π.1 v < π.1 (π.1 v) := (Finset.mem_filter.mp hu1).2
    have h2 : v < π.1 v := (Finset.mem_filter.mp hv).2
    rw [π.apply_apply] at h1
    exact lt_asymm h1 h2
  have hcard : n = 2 * #(Finset.univ.filter fun u : Fin n ↦ u < π.1 u) := by
    have hu : #(Finset.univ : Finset (Fin n)) =
        #(Finset.univ.filter fun u : Fin n ↦ u < π.1 u) +
          #((Finset.univ.filter fun u : Fin n ↦ u < π.1 u).image π.1) := by
      conv_lhs => rw [hpart]
      exact Finset.card_union_of_disjoint hdisj
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ π.1.injective] at hu
    omega
  omega

private lemma prod_filter_lt_const_mul {α 𝕂 : Type*} [Fintype α] [LinearOrder α] [CommRing 𝕂]
    (π : TauCeti.PerfectMatching α) (c : 𝕂) (f : α → 𝕂) :
    (∏ u ∈ Finset.univ.filter (fun u : α ↦ u < π.1 u), c * f u) =
      c ^ #(Finset.univ.filter fun u : α ↦ u < π.1 u) *
        ∏ u ∈ Finset.univ.filter (fun u : α ↦ u < π.1 u), f u := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma prod_filter_lt_indicator_symm {n : ℕ} (π : TauCeti.PerfectMatching (Fin n))
    {R : Type*} [CommRing R] (P : Fin n → Fin n → Prop) [DecidablePred (fun u ↦ P u (π.1 u))]
    [Decidable (∀ u : Fin n, P u (π.1 u))]
    (hPsymm : ∀ u v : Fin n, P u v → P v u) :
    (∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
        if P u (π.1 u) then (1 : R) else 0) =
      if ∀ u : Fin n, P u (π.1 u) then (1 : R) else 0 := by
  by_cases h : ∀ u : Fin n, P u (π.1 u)
  · have h1 : (if ∀ u : Fin n, P u (π.1 u) then (1 : R) else 0) = 1 := by
      split_ifs; rfl
    rw [h1]
    exact Finset.prod_eq_one fun u _ ↦ by
      split_ifs with hp
      · rfl
      · exact absurd (h u) hp
  · have h0 : (if ∀ u : Fin n, P u (π.1 u) then (1 : R) else 0) = 0 := by
      split_ifs; rfl
    rw [h0]
    obtain ⟨u, hu⟩ := not_forall.mp h
    rcases lt_trichotomy u (π.1 u) with hlt | heq | hgt
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
        (by split_ifs; rfl)
    · exact (π.apply_ne u heq.symm).elim
    · have hmem : π.1 u ∈ Finset.univ.filter (fun v : Fin n ↦ v < π.1 v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [π.apply_apply]⟩
      have hnp : ¬ P (π.1 u) (π.1 (π.1 u)) := fun h' ↦ by
        rw [π.apply_apply] at h'
        exact hu (hPsymm _ _ h')
      exact Finset.prod_eq_zero hmem (by split_ifs; rfl)

/-- **Real Ginibre entry-product expectation (Isserlis–Wick)**:
for any `n : ℕ` and index tuples `r : Fin n → Fin M`, `c : Fin n → Fin N`,
`∫ G, (∏ u, G (r u) (c u)) ∂(realGinibreMeasure M N)` equals
`(2 : ℝ)⁻¹ ^ (n / 2) * ∑ π, if ∀ u, r u = r (π.1 u) ∧ c u = c (π.1 u) then 1 else 0`
(summed over `π : TauCeti.PerfectMatching (Fin n)`). Vanishes automatically when `n` is odd. -/
theorem integral_prod_realGinibre_entry {M N n : ℕ} (r : Fin n → Fin M) (c : Fin n → Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℝ, (∏ u : Fin n, G (r u) (c u)) ∂(realGinibreMeasure M N) =
      (2 : ℝ)⁻¹ ^ (n / 2) *
        ∑ π : TauCeti.PerfectMatching (Fin n),
          if ∀ u : Fin n, r u = r (π.1 u) ∧ c u = c (π.1 u) then (1 : ℝ) else 0 := by
  let S : Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ := (1 / 2 : ℝ) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hlaw := hasLaw_vec_realGinibreMeasure M N
  have hmeas_eval : Measurable fun x : EuclideanSpace ℝ (Fin M × Fin N) ↦
      ∏ u : Fin n, x (r u, c u) :=
    Finset.measurable_prod _ fun u _ ↦ (EuclideanSpace.proj (r u, c u)).continuous.measurable
  have hcomp : ∫ G : Matrix (Fin M) (Fin N) ℝ, (∏ u : Fin n, G (r u) (c u))
      ∂(realGinibreMeasure M N) =
      ∫ x : EuclideanSpace ℝ (Fin M × Fin N), (∏ u : Fin n, x (r u, c u))
        ∂(multivariateGaussian 0 S) := by
    simpa [S, Function.comp_def] using hlaw.integral_comp hmeas_eval.aestronglyMeasurable
  rw [hcomp, isserlis_multivariateGaussian_zero_perfectMatching hS (fun u ↦ (r u, c u)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hterm : (∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
      S (r u, c u) (r (π.1 u), c (π.1 u))) =
      ∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
        (2 : ℝ)⁻¹ * (if r u = r (π.1 u) ∧ c u = c (π.1 u) then 1 else 0) :=
    Finset.prod_congr rfl fun u _ ↦ by
      simp [S, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  rw [hterm, prod_filter_lt_const_mul, card_filter_lt_perfectMatching]
  congr 1
  exact prod_filter_lt_indicator_symm π (fun u v ↦ r u = r v ∧ c u = c v)
    fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩

/-- **Complex Ginibre bipartite Wick formula**:
`∫ G, (∏ u, star (G (j₁ u) (i₁ u))) * (∏ v, G (j₂ v) (i₂ v)) ∂(complexGinibreMeasure M N)`
equals `∑ π : Equiv.Perm (Fin n), if ∀ u, j₁ u = j₂ (π u) ∧ i₁ u = i₂ (π u) then 1 else 0`. -/
theorem integral_prod_complexGinibre_entry_mul_conj {M N n : ℕ}
    (j₁ j₂ : Fin n → Fin M) (i₁ i₂ : Fin n → Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ,
        (∏ u : Fin n, star (G (j₁ u) (i₁ u))) * (∏ v : Fin n, G (j₂ v) (i₂ v))
        ∂(complexGinibreMeasure M N) =
      ∑ π : Equiv.Perm (Fin n),
        if ∀ u : Fin n, j₁ u = j₂ (π u) ∧ i₁ u = i₂ (π u) then (1 : ℂ) else 0 := by
  let cX : Fin n → Fin (2 * (M * N)) → ℂ := fun u k ↦
    star (complexEntryCoeff M N (j₁ u, i₁ u) k)
  let cY : Fin n → Fin (2 * (M * N)) → ℂ := fun v k ↦
    complexEntryCoeff M N (j₂ v, i₂ v) k
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u v ↦
    if j₁ u = j₂ v ∧ i₁ u = i₂ v then 1 else 0
  have hlaw := hasLaw_stdRealGaussianPi_complexGinibre M N
  have hrew : (fun G : Matrix (Fin M) (Fin N) ℂ ↦
      (∏ u : Fin n, star (G (j₁ u) (i₁ u))) * (∏ v : Fin n, G (j₂ v) (i₂ v))) =
      (fun g : Fin (2 * (M * N)) → ℝ ↦
        (∏ u ∈ (Finset.univ : Finset (Fin n)), ∑ k : Fin (2 * (M * N)), cX u k * (g k : ℂ)) *
        (∏ v ∈ (Finset.univ : Finset (Fin n)), ∑ k : Fin (2 * (M * N)), cY v k * (g k : ℂ))) ∘
        realCoordsOfComplexMatrix M N := by
    ext G
    simp only [Function.comp_apply]
    congr 1
    · refine Finset.prod_congr rfl fun u _ ↦ ?_
      have h := complexMatrix_star_entry_eq_linForm M N G j₁ i₁ u
      simpa [linForm_apply, cX] using h
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      have h := complexMatrix_entry_eq_linForm M N G j₂ i₂ v
      simpa [linForm_apply, cY] using h
  have hmeas_g : Measurable (fun g : Fin (2 * (M * N)) → ℝ ↦
      (∏ u ∈ (Finset.univ : Finset (Fin n)), ∑ k : Fin (2 * (M * N)), cX u k * (g k : ℂ)) *
      (∏ v ∈ (Finset.univ : Finset (Fin n)), ∑ k : Fin (2 * (M * N)), cY v k * (g k : ℂ))) := by
    fun_prop
  rw [hrew, hlaw.integral_comp hmeas_g.aestronglyMeasurable,
    integral_mul_prod_linForm_eq_permanent cX cY
      (fun u u' ↦ sum_star_complexEntryCoeff_mul_star M N (j₁ u, i₁ u) (j₁ u', i₁ u'))
      (fun v v' ↦ sum_complexEntryCoeff_mul M N (j₂ v, i₂ v) (j₂ v', i₂ v'))
      B (fun u v ↦ by
        dsimp only [B, cX, cY]
        rw [sum_star_complexEntryCoeff_mul]
        simp [Matrix.of_apply, Prod.mk.injEq])
      Finset.univ Finset.univ (Equiv.refl _)]
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr (Equiv.subtypeUnivEquiv
      (p := (· ∈ (Finset.univ : Finset (Fin n)))) fun _ ↦ Finset.mem_univ _))
    (fun σ : Equiv.Perm ↥(Finset.univ : Finset (Fin n)) ↦
      ∏ u : ↥(Finset.univ : Finset (Fin n)),
        (Matrix.of fun i : ↥(Finset.univ : Finset (Fin n)) ↦
          fun j : ↥(Finset.univ : Finset (Fin n)) ↦ B i.1 (Equiv.refl _ j).1)ᵀ (σ u) u)
    (fun π : Equiv.Perm (Fin n) ↦
      if ∀ u : Fin n, j₁ u = j₂ (π u) ∧ i₁ u = i₂ (π u) then (1 : ℂ) else 0)
    fun σ ↦ ?_
  have hprod : (∏ u : ↥(Finset.univ : Finset (Fin n)),
        (Matrix.of fun i : ↥(Finset.univ : Finset (Fin n)) ↦
          fun j : ↥(Finset.univ : Finset (Fin n)) ↦ B i.1 (Equiv.refl _ j).1)ᵀ (σ u) u) =
      ∏ u : Fin n, if j₁ u = j₂ ((σ ⟨u, Finset.mem_univ u⟩).1) ∧
        i₁ u = i₂ ((σ ⟨u, Finset.mem_univ u⟩).1) then (1 : ℂ) else 0 := by
    refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _) _ _ fun u ↦ ?_
    simp [B]
  rw [hprod]
  by_cases hall : ∀ u : Fin n, j₁ u = j₂ ((σ ⟨u, Finset.mem_univ u⟩).1) ∧
      i₁ u = i₂ ((σ ⟨u, Finset.mem_univ u⟩).1)
  · have h1 : ∀ u : Fin n, j₁ u = j₂ ((Equiv.permCongr (Equiv.subtypeUnivEquiv
        fun _ ↦ Finset.mem_univ _)) σ u) ∧
        i₁ u = i₂ ((Equiv.permCongr (Equiv.subtypeUnivEquiv
          fun _ ↦ Finset.mem_univ _)) σ u) := fun u ↦ by simpa using hall u
    rw [Finset.prod_eq_one fun u _ ↦ by split_ifs with hp <;> [rfl; exact absurd (hall u) hp]]
    exact Eq.symm (by split_ifs; rfl)
  · have hn1 : ¬ ∀ u : Fin n, j₁ u = j₂ ((Equiv.permCongr (Equiv.subtypeUnivEquiv
        fun _ ↦ Finset.mem_univ _)) σ u) ∧
        i₁ u = i₂ ((Equiv.permCongr (Equiv.subtypeUnivEquiv
          fun _ ↦ Finset.mem_univ _)) σ u) := fun h' ↦ hall fun u ↦ by simpa using h' u
    obtain ⟨u, hu⟩ := not_forall.mp hall
    rw [Finset.prod_eq_zero (Finset.mem_univ u) (by split_ifs; rfl)]
    exact Eq.symm (by split_ifs; rfl)

private lemma measurable_prod_linForm {n r : ℕ} (c : Fin n → Fin r → ℂ) :
    Measurable (fun g : Fin r → ℝ ↦ ∏ u : Fin n, linForm c u g) :=
  Finset.measurable_prod _ fun _ _ ↦ Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply k))

private lemma integral_prod_gue_eq_linForm {N n : ℕ} (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ, (∏ u : Fin n, H (r u) (c u)) ∂(gueMeasure N) =
      ∫ g : Fin (2 * (N * N)) → ℝ,
        (∏ u : Fin n, linForm (fun u k ↦ (1 / 2 : ℂ) *
          (star (complexEntryCoeff N N (c u, r u) k) +
            complexEntryCoeff N N (r u, c u) k)) u g) ∂(stdRealGaussianPi (2 * (N * N))) := by
  let coeff : Fin n → Fin (2 * (N * N)) → ℂ := fun u k ↦
    (1 / 2 : ℂ) * (star (complexEntryCoeff N N (c u, r u) k) +
      complexEntryCoeff N N (r u, c u) k)
  have hm : Measurable (fun H : Matrix (Fin N) (Fin N) ℂ ↦ ∏ u : Fin n, H (r u) (c u)) :=
    Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply
  rw [gueMeasure_def, integral_map (measurable_gueTransform N).aemeasurable hm.aestronglyMeasurable]
  have hrew : (fun G : Matrix (Fin N) (Fin N) ℂ ↦
      ∏ u : Fin n, ((1 / 2 : ℂ) • (Gᴴ + G)) (r u) (c u)) =
      (fun g : Fin (2 * (N * N)) → ℝ ↦ ∏ u : Fin n, linForm coeff u g) ∘
        realCoordsOfComplexMatrix N N := by
    ext G
    simp only [Function.comp_apply, linForm_apply]
    exact Finset.prod_congr rfl fun u _ ↦ gue_entry_eq_linForm N G r c u
  rw [hrew, (hasLaw_stdRealGaussianPi_complexGinibre N N).integral_comp
    (measurable_prod_linForm coeff).aestronglyMeasurable]

/-- **GUE entry-product vanishing for odd `n`**. -/
theorem integral_prod_gue_entry_of_odd {N n : ℕ} (hn : Odd n) (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ, (∏ u : Fin n, H (r u) (c u)) ∂(gueMeasure N) = 0 := by
  rw [integral_prod_gue_eq_linForm, isserlis_linForm_stdRealGaussianPi_of_odd hn]

/-- **GUE entry-product Isserlis–Wick formula (pair-partition form)**:
`∫ H, (∏ u, H (r u) (c u)) ∂(gueMeasure N)` equals the sum over `Finpartition.IsPairing` of
`pairBlockWeight` products with GUE pair covariance `(1 / 2 : ℂ) * δ_{r u, c v} δ_{c u, r v}`. -/
theorem integral_prod_gue_entry_pairing {N n : ℕ} (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ, (∏ u : Fin n, H (r u) (c u)) ∂(gueMeasure N) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight
          (fun u v ↦ (1 / 2 : ℂ) * (if r u = c v ∧ c u = r v then 1 else 0)) B := by
  let coeff : Fin n → Fin (2 * (N * N)) → ℂ := fun u k ↦
    (1 / 2 : ℂ) * (star (complexEntryCoeff N N (c u, r u) k) +
      complexEntryCoeff N N (r u, c u) k)
  rw [integral_prod_gue_eq_linForm, isserlis_linForm_stdRealGaussianPi_pairing]
  refine Finset.sum_congr rfl fun P _ ↦ prod_pairBlockWeight_congr fun u _ v _ _ ↦ ?_
  rw [pairCov_apply]
  have hsplit : (∑ k : Fin (2 * (N * N)),
      ((1 / 2 : ℂ) * (star (complexEntryCoeff N N (c u, r u) k) +
        complexEntryCoeff N N (r u, c u) k)) *
      ((1 / 2 : ℂ) * (star (complexEntryCoeff N N (c v, r v) k) +
        complexEntryCoeff N N (r v, c v) k))) =
      (1 / 4 : ℂ) * (
        (∑ k, star (complexEntryCoeff N N (c u, r u) k) *
          star (complexEntryCoeff N N (c v, r v) k)) +
        (∑ k, star (complexEntryCoeff N N (c u, r u) k) *
          complexEntryCoeff N N (r v, c v) k) +
        (∑ k, complexEntryCoeff N N (r u, c u) k *
          star (complexEntryCoeff N N (c v, r v) k)) +
        (∑ k, complexEntryCoeff N N (r u, c u) k *
          complexEntryCoeff N N (r v, c v) k)) := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit, sum_star_complexEntryCoeff_mul_star, sum_star_complexEntryCoeff_mul,
    show (∑ k, complexEntryCoeff N N (r u, c u) k * star (complexEntryCoeff N N (c v, r v) k)) =
      ∑ k, star (complexEntryCoeff N N (c v, r v) k) * complexEntryCoeff N N (r u, c u) k from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    sum_star_complexEntryCoeff_mul, sum_complexEntryCoeff_mul]
  simp only [Prod.mk.injEq, zero_add, add_zero]
  split_ifs <;> first | tauto | norm_num

/-- **GUE entry-product Isserlis–Wick formula (involution form)**:
for any `n : ℕ` and index tuples `r c : Fin n → Fin N`,
`∫ H, (∏ u, H (r u) (c u)) ∂(gueMeasure N)` equals `(2 : ℂ)⁻¹ ^ (n / 2)` times
`∑ π : TauCeti.PerfectMatching (Fin n), if ∀ u, r u = c (π.1 u) then 1 else 0`.
Vanishes automatically when `n` is odd. -/
theorem integral_prod_gue_entry {N n : ℕ} (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ, (∏ u : Fin n, H (r u) (c u)) ∂(gueMeasure N) =
      (2 : ℂ)⁻¹ ^ (n / 2) *
        ∑ π : TauCeti.PerfectMatching (Fin n),
          if ∀ u : Fin n, r u = c (π.1 u) then (1 : ℂ) else 0 := by
  rw [integral_prod_gue_entry_pairing r c,
    sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt (fun u v ↦ by
      congr 1
      exact ite_congr
        (propext ⟨fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp_rw [one_div]
  rw [prod_filter_lt_const_mul, card_filter_lt_perfectMatching]
  congr 1
  have heqv : (∀ u : Fin n, r u = c (π.1 u) ∧ c u = r (π.1 u)) ↔
      (∀ u : Fin n, r u = c (π.1 u)) :=
    ⟨fun h u ↦ (h u).1,
     fun h u ↦ ⟨h u, ((h (π.1 u)).trans (congrArg c (π.apply_apply u))).symm⟩⟩
  exact (prod_filter_lt_indicator_symm π (fun u v ↦ r u = c v ∧ c u = r v)
    (fun _ _ ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)).trans
    (ite_congr (propext heqv) (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- **GUE cyclic trace-walk expectation formula**:
for `i : Fin n → Fin N`, `∫ H, (∏ u, H (i u) (i (finRotate n u))) ∂(gueMeasure N)` equals
`(2 : ℂ)⁻¹ ^ (n / 2)` times `∑ π, if ∀ u, i u = i (finRotate n (π.1 u)) then 1 else 0`. -/
theorem integral_prod_gue_entry_rotate {N n : ℕ} (i : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℂ,
        (∏ u : Fin n, H (i u) (i (finRotate n u))) ∂(gueMeasure N) =
      (2 : ℂ)⁻¹ ^ (n / 2) *
        ∑ π : TauCeti.PerfectMatching (Fin n),
          if ∀ u : Fin n, i u = i (finRotate n (π.1 u)) then (1 : ℂ) else 0 :=
  integral_prod_gue_entry i (fun u ↦ i (finRotate n u))

private lemma integral_prod_goe_eq_linForm {N n : ℕ} (r c : Fin n → Fin N) :
    ((∫ H : Matrix (Fin N) (Fin N) ℝ, (∏ u : Fin n, H (r u) (c u)) ∂(goeMeasure N) : ℝ) : ℂ) =
      ∫ g : Fin (N * N) → ℝ,
        (∏ u : Fin n, linForm (fun u k ↦
          (if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) +
          (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) u g)
        ∂(stdRealGaussianPi (N * N)) := by
  let coeff : Fin n → Fin (N * N) → ℂ := fun u k ↦
    (if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) +
      (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)
  have hm : Measurable (fun H : Matrix (Fin N) (Fin N) ℝ ↦
      ((∏ u : Fin n, H (r u) (c u) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply)
  rw [← integral_complex_ofReal, goeMeasure_def,
    integral_map (measurable_goeTransform N).aemeasurable hm.aestronglyMeasurable]
  have hrew : (fun G : Matrix (Fin N) (Fin N) ℝ ↦
      ((∏ u : Fin n, ((1 / 2 : ℝ) • (Gᵀ + G)) (r u) (c u) : ℝ) : ℂ)) =
      (fun g : Fin (N * N) → ℝ ↦ ∏ u : Fin n, linForm coeff u g) ∘
        fun G k ↦ Real.sqrt 2 * G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
    ext G
    simp only [Function.comp_apply, Complex.ofReal_prod, linForm_apply]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simpa [coeff, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul] using
      goe_entry_eq_linForm N G r c u
  rw [hrew, (hasLaw_stdRealGaussianPi_realGinibre N N).integral_comp
    (measurable_prod_linForm coeff).aestronglyMeasurable]

/-- **GOE entry-product vanishing for odd `n`**. -/
theorem integral_prod_goe_entry_of_odd {N n : ℕ} (hn : Odd n) (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℝ, (∏ u : Fin n, H (r u) (c u)) ∂(goeMeasure N) = 0 := by
  apply Complex.ofReal_injective
  rw [integral_prod_goe_eq_linForm, isserlis_linForm_stdRealGaussianPi_of_odd hn,
    Complex.ofReal_zero]

/-- **GOE entry-product Isserlis–Wick formula (pair-partition form)**:
`∫ H, (∏ u, H (r u) (c u)) ∂(goeMeasure N)` equals the sum over `Finpartition.IsPairing` of
products of `pairBlockWeight`s with the GOE pair covariance. -/
theorem integral_prod_goe_entry_pairing {N n : ℕ} (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℝ, (∏ u : Fin n, H (r u) (c u)) ∂(goeMeasure N) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight
          (fun u v ↦ (1 / 4 : ℝ) *
            ((if r u = c v ∧ c u = r v then 1 else 0) +
             (if r u = r v ∧ c u = c v then 1 else 0))) B := by
  let coeff : Fin n → Fin (N * N) → ℂ := fun u k ↦
    (if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) +
      (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)
  apply Complex.ofReal_injective
  rw [integral_prod_goe_eq_linForm, isserlis_linForm_stdRealGaussianPi_pairing, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  rw [ofReal_pairBlockWeight]
  refine pairBlockWeight_congr fun u _ v _ _ ↦ ?_
  rw [pairCov_apply]
  have hsingle (p q : Fin N × Fin N) :
      (∑ k : Fin (N * N),
        (if k = finProdFinEquiv p then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
        (if k = finProdFinEquiv q then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) =
      if p = q then (8 : ℂ)⁻¹ else 0 := by
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single (finProdFinEquiv p)]
      · simp only [↓reduceIte]
        rw [← mul_inv, ← Complex.ofReal_mul]
        have hval : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = (8 : ℝ) := by
          calc (2 * Real.sqrt 2) * (2 * Real.sqrt 2)
              = 4 * (Real.sqrt 2) ^ 2 := by ring
            _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 8 := by norm_num
        rw [hval]
        norm_num
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkp : k = finProdFinEquiv p
      · subst hkp
        simp [finProdFinEquiv.injective.ne hpq]
      · simp [hkp]
  have hexp : (∑ k : Fin (N * N), coeff u k * coeff v k) =
      (∑ k, (if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (if k = finProdFinEquiv (r v, c v) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) +
      (∑ k, (if k = finProdFinEquiv (r u, c u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (if k = finProdFinEquiv (c v, r v) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) +
      (∑ k, (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (if k = finProdFinEquiv (r v, c v) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) +
      (∑ k, (if k = finProdFinEquiv (c u, r u) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (if k = finProdFinEquiv (c v, r v) then ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [coeff]
    ring
  rw [hexp, hsingle, hsingle, hsingle, hsingle]
  simp only [Prod.mk.injEq]
  split_ifs <;> first | tauto | norm_num

/-- **GOE entry-product Isserlis–Wick formula (involution form)**:
for any `n : ℕ` and index tuples `r c : Fin n → Fin N`,
`∫ H, (∏ u, H (r u) (c u)) ∂(goeMeasure N)` equals `(4 : ℝ)⁻¹ ^ (n / 2)` times the sum over
`π : TauCeti.PerfectMatching (Fin n)` of `∏ u ∈ univ.filter (· < π.1 ·)` of
`(if r u = c (π.1 u) ∧ c u = r (π.1 u) then 1 else 0) +`
`(if r u = r (π.1 u) ∧ c u = c (π.1 u) then 1 else 0)`. -/
theorem integral_prod_goe_entry {N n : ℕ} (r c : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℝ, (∏ u : Fin n, H (r u) (c u)) ∂(goeMeasure N) =
      (4 : ℝ)⁻¹ ^ (n / 2) *
        ∑ π : TauCeti.PerfectMatching (Fin n),
          ∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
            ((if r u = c (π.1 u) ∧ c u = r (π.1 u) then (1 : ℝ) else 0) +
             (if r u = r (π.1 u) ∧ c u = c (π.1 u) then 1 else 0)) := by
  rw [integral_prod_goe_entry_pairing r c,
    sum_isPairing_pairBlockWeight_eq_sum_perfectMatching_filter_lt (fun u v ↦ by
      congr 1
      congr 1
      · exact ite_congr
          (propext ⟨fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩, fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      · exact ite_congr
          (propext ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp_rw [one_div]
  rw [prod_filter_lt_const_mul, card_filter_lt_perfectMatching]

/-- **GOE cyclic trace-walk expectation formula**:
for `i : Fin n → Fin N`,
`∫ H, (∏ u, H (i u) (i (finRotate n u))) ∂(goeMeasure N)` equals the involution sum over
`TauCeti.PerfectMatching (Fin n)` with untwisted and Möbius-twisted pair terms. -/
theorem integral_prod_goe_entry_rotate {N n : ℕ} (i : Fin n → Fin N) :
    ∫ H : Matrix (Fin N) (Fin N) ℝ,
        (∏ u : Fin n, H (i u) (i (finRotate n u))) ∂(goeMeasure N) =
      (4 : ℝ)⁻¹ ^ (n / 2) *
        ∑ π : TauCeti.PerfectMatching (Fin n),
          ∏ u ∈ Finset.univ.filter (fun u : Fin n ↦ u < π.1 u),
            ((if i u = i (finRotate n (π.1 u)) ∧ i (finRotate n u) = i (π.1 u) then
              (1 : ℝ) else 0) +
             (if i u = i (π.1 u) ∧ i (finRotate n u) = i (finRotate n (π.1 u)) then 1 else 0)) :=
  integral_prod_goe_entry i (fun u ↦ i (finRotate n u))

/-- **LUE entry-product Wick formula**:
for any `n : ℕ` and index tuples `r c : Fin n → Fin N`,
`∫ W, (∏ u, W (r u) (c u)) ∂(lueMeasure M N)` equals
`∑ j : Fin n → Fin M, ∑ π : Equiv.Perm (Fin n), if ∀ u, j u = j (π u) ∧ r u = c (π u) then 1`
`else 0`. -/
theorem integral_prod_lue_entry {M N n : ℕ} (r c : Fin n → Fin N) :
    ∫ W : Matrix (Fin N) (Fin N) ℂ, (∏ u : Fin n, W (r u) (c u)) ∂(lueMeasure M N) =
      ∑ j : Fin n → Fin M, ∑ π : Equiv.Perm (Fin n),
        if ∀ u : Fin n, j u = j (π u) ∧ r u = c (π u) then (1 : ℂ) else 0 := by
  have hm : Measurable (fun W : Matrix (Fin N) (Fin N) ℂ ↦ ∏ u : Fin n, W (r u) (c u)) :=
    Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply
  rw [lueMeasure_def,
    integral_map (measurable_lueTransform M N).aemeasurable hm.aestronglyMeasurable]
  have hexp : (fun G : Matrix (Fin M) (Fin N) ℂ ↦ ∏ u : Fin n, (Gᴴ * G) (r u) (c u)) =
      fun G ↦ ∑ j : Fin n → Fin M,
        (∏ u : Fin n, star (G (j u) (r u))) * (∏ v : Fin n, G (j v) (c v)) := by
    ext G
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.prod_sum,
      Finset.prod_mul_distrib]
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦ ?_]
  · exact Finset.sum_congr rfl fun j _ ↦ integral_prod_complexGinibre_entry_mul_conj j j r c
  · have hprod : (fun G : Matrix (Fin M) (Fin N) ℂ ↦
        (∏ u : Fin n, star (G (j u) (r u))) * (∏ v : Fin n, G (j v) (c v))) =
        fun G ↦ ∏ z ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
          if Sum.elim (fun _ ↦ true) (fun _ ↦ false) z then
            star (G (Sum.elim j j z) (Sum.elim r c z))
          else
            G (Sum.elim j j z) (Sum.elim r c z) := by
      ext G
      rw [Fintype.prod_sum_type]
      simp
    rw [hprod]
    exact integrable_prod_complexGinibre_entry M N Finset.univ _ _ _

/-- **LUE cyclic trace-walk expectation formula**:
for `i : Fin n → Fin N`,
`∫ W, (∏ u, W (i u) (i (finRotate n u))) ∂(lueMeasure M N)` equals
`∑ j : Fin n → Fin M, ∑ π : Equiv.Perm (Fin n),`
`if ∀ u, j u = j (π u) ∧ i u = i (finRotate n (π u)) then 1 else 0`. -/
theorem integral_prod_lue_entry_rotate {M N n : ℕ} (i : Fin n → Fin N) :
    ∫ W : Matrix (Fin N) (Fin N) ℂ,
        (∏ u : Fin n, W (i u) (i (finRotate n u))) ∂(lueMeasure M N) =
      ∑ j : Fin n → Fin M, ∑ π : Equiv.Perm (Fin n),
        if ∀ u : Fin n, j u = j (π u) ∧ i u = i (finRotate n (π u)) then (1 : ℂ) else 0 :=
  integral_prod_lue_entry i (fun u ↦ i (finRotate n u))

/-- **LOE entry-product Isserlis–Wick formula**:
for any `n : ℕ` and index tuples `r c : Fin n → Fin N`,
`∫ W, (∏ u, W (r u) (c u)) ∂(loeMeasure M N)` equals `(2 : ℝ)⁻¹ ^ n` times the sum over
`j : Fin n → Fin M` and `π : TauCeti.PerfectMatching (Fin (2 * n))` of the index-matching
indicator across the `2 * n` half-edges `(0, u)` (`G (j u) (r u)`) and `(1, u)`
(`G (j u) (c u)`), encoded by `finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)`. -/
theorem integral_prod_loe_entry {M N n : ℕ} (r c : Fin n → Fin N) :
    ∫ W : Matrix (Fin N) (Fin N) ℝ, (∏ u : Fin n, W (r u) (c u)) ∂(loeMeasure M N) =
      (2 : ℝ)⁻¹ ^ n * ∑ j : Fin n → Fin M, ∑ π : TauCeti.PerfectMatching (Fin (2 * n)),
        if ∀ k : Fin (2 * n),
            j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.1 k)).2 ∧
            (if (finProdFinEquiv.symm k).1 = 0 then r (finProdFinEquiv.symm k).2
              else c (finProdFinEquiv.symm k).2) =
            (if (finProdFinEquiv.symm (π.1 k)).1 = 0 then r (finProdFinEquiv.symm (π.1 k)).2
              else c (finProdFinEquiv.symm (π.1 k)).2)
        then (1 : ℝ) else 0 := by
  have hm : Measurable (fun W : Matrix (Fin N) (Fin N) ℝ ↦ ∏ u : Fin n, W (r u) (c u)) :=
    Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply
  rw [loeMeasure_def,
    integral_map (measurable_loeTransform M N).aemeasurable hm.aestronglyMeasurable]
  have hexp : (fun G : Matrix (Fin M) (Fin N) ℝ ↦ ∏ u : Fin n, (Gᵀ * G) (r u) (c u)) =
      fun G ↦ ∑ j : Fin n → Fin M, ∏ k : Fin (2 * n),
        G (j (finProdFinEquiv.symm k).2)
          (if (finProdFinEquiv.symm k).1 = 0 then r (finProdFinEquiv.symm k).2
            else c (finProdFinEquiv.symm k).2) := by
    ext G
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fintype.prod_equiv (finProdFinEquiv (m := 2) (n := n))
      (fun p : Fin 2 × Fin n ↦ G (j p.2) (if p.1 = 0 then r p.2 else c p.2))
      (fun k : Fin (2 * n) ↦ G (j (finProdFinEquiv.symm k).2)
        (if (finProdFinEquiv.symm k).1 = 0 then r (finProdFinEquiv.symm k).2
          else c (finProdFinEquiv.symm k).2))
      fun p ↦ by simp]
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    simp [Finset.prod_mul_distrib]
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦
    integrable_prod_realGinibre_entry M N Finset.univ _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_prod_realGinibre_entry]
  simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]

/-- **LOE cyclic trace-walk expectation formula**:
for `i : Fin n → Fin N`,
`∫ W, (∏ u, W (i u) (i (finRotate n u))) ∂(loeMeasure M N)` expressed over `j : Fin n → Fin M`
and `π : TauCeti.PerfectMatching (Fin (2 * n))`. -/
theorem integral_prod_loe_entry_rotate {M N n : ℕ} (i : Fin n → Fin N) :
    ∫ W : Matrix (Fin N) (Fin N) ℝ,
        (∏ u : Fin n, W (i u) (i (finRotate n u))) ∂(loeMeasure M N) =
      (2 : ℝ)⁻¹ ^ n * ∑ j : Fin n → Fin M, ∑ π : TauCeti.PerfectMatching (Fin (2 * n)),
        if ∀ k : Fin (2 * n),
            j (finProdFinEquiv.symm k).2 = j (finProdFinEquiv.symm (π.1 k)).2 ∧
            (if (finProdFinEquiv.symm k).1 = 0 then i (finProdFinEquiv.symm k).2
              else i (finRotate n (finProdFinEquiv.symm k).2)) =
            (if (finProdFinEquiv.symm (π.1 k)).1 = 0 then i (finProdFinEquiv.symm (π.1 k)).2
              else i (finRotate n (finProdFinEquiv.symm (π.1 k)).2))
        then (1 : ℝ) else 0 :=
  integral_prod_loe_entry i (fun u ↦ i (finRotate n u))

end IsserlisWick

/-! ### 5. Non-Vacuity Witnesses (`M = 2, N = 2`) -/

section NonVacuity

/-- Non-vacuity witness: diagonal entry variance of `goeMeasure 2` is `1 / 2 ≠ 0`. -/
theorem integral_goe_fin_two_cov_diag :
    (∫ H : Matrix (Fin 2) (Fin 2) ℝ, H 0 0 * H 0 0 ∂(goeMeasure 2)) = 1 / 2 ∧
      (∫ H : Matrix (Fin 2) (Fin 2) ℝ, H 0 0 * H 0 0 ∂(goeMeasure 2)) ≠ 0 := by
  rw [integral_goe_entry_mul]
  norm_num

/-- Non-vacuity witness: off-diagonal entry variance of `goeMeasure 2` is `1 / 4 ≠ 0`. -/
theorem integral_goe_fin_two_cov_offDiag :
    (∫ H : Matrix (Fin 2) (Fin 2) ℝ, H 0 1 * H 0 1 ∂(goeMeasure 2)) = 1 / 4 ∧
      (∫ H : Matrix (Fin 2) (Fin 2) ℝ, H 0 1 * H 0 1 ∂(goeMeasure 2)) ≠ 0 := by
  rw [integral_goe_entry_mul]
  norm_num

/-- Non-vacuity witness: `H 0 1 * H 1 0` under `gueMeasure 2` has expectation `1 / 2 ≠ 0`. -/
theorem integral_gue_fin_two_cov_ne_zero :
    (∫ H : Matrix (Fin 2) (Fin 2) ℂ, H 0 1 * H 1 0 ∂(gueMeasure 2)) = 1 / 2 ∧
      (∫ H : Matrix (Fin 2) (Fin 2) ℂ, H 0 1 * H 1 0 ∂(gueMeasure 2)) ≠ 0 := by
  rw [integral_gue_entry_mul]
  norm_num

/-- Non-vacuity witness: diagonal entry `(0, 0)` of `loeMeasure 2 2` has expectation `1 ≠ 0`. -/
theorem integral_loe_fin_two_entry :
    (∫ W : Matrix (Fin 2) (Fin 2) ℝ, W 0 0 ∂(loeMeasure 2 2)) = 1 := by
  have h := integral_prod_loe_entry (M := 2) (N := 2) (n := 1) (fun _ ↦ 0) (fun _ ↦ 0)
  simp only [Fin.prod_univ_one] at h
  rw [h]
  have hcard : Fintype.card (TauCeti.PerfectMatching (Fin (2 * 1))) = 1 := by
    simpa using TauCeti.card_perfectMatching (Fin (2 * 1)) (m := 1) (by simp)
  trans (2 : ℝ)⁻¹ ^ 1 *
      ∑ _j : Fin 1 → Fin 2, ∑ _π : TauCeti.PerfectMatching (Fin (2 * 1)), (1 : ℝ)
  · congr 1
  · simp [hcard]

/-- Non-vacuity witness: diagonal entry `(0, 0)` of `lueMeasure 2 2` has expectation `2 ≠ 0`. -/
theorem integral_lue_fin_two_entry :
    (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 0 0 ∂(lueMeasure 2 2)) = 2 := by
  have h := integral_prod_lue_entry (M := 2) (N := 2) (n := 1) (fun _ ↦ 0) (fun _ ↦ 0)
  simp only [Fin.prod_univ_one] at h
  rw [h]
  trans ∑ _j : Fin 1 → Fin 2, ∑ _π : Equiv.Perm (Fin 1), (1 : ℂ)
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
    have hall : ∀ u : Fin 1, j u = j (π u) ∧ True :=
      fun u ↦ ⟨congrArg j (Subsingleton.elim _ _), trivial⟩
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hall).elim
  · simp

end NonVacuity

end Papers.arxiv_2510_22308
