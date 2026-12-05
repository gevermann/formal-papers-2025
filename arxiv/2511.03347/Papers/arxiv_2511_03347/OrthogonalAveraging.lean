module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2511_03347.NoiseConversion
public import Papers.arxiv_2511_03347.Stationarity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2511_03347.AveragingEffective

/-!
# Higher-Dimensional Orthogonal-Diagonalized Averaging and Klimontovich Preservation

This module formalizes the $U\Lambda(\mathbf{x}, \mathbf{y})U^\top$ averaging family, the
Bochner matrix identity for the effective diffusion tensor, the preservation of the Klimontovich
reversibility condition under averaging, and the Case-1 quotient-rule sign repair from Section 4.5
of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03347.diagOrthogonalMatrix`, `Papers.arxiv_2511_03347.avgPartitionZ`,
  `Papers.arxiv_2511_03347.effectiveDiagSq`,
  `Papers.arxiv_2511_03347.effectiveOrthogonalSigma`
* `Papers.arxiv_2511_03347.diffusionMatrix_effectiveOrthogonalSigma`,
  `Papers.arxiv_2511_03347.diffusionMatrix_effectiveOrthogonalSigma_eq_integral`
* `Papers.arxiv_2511_03347.effectiveTermT1`, `Papers.arxiv_2511_03347.effectiveTermT2`,
  `Papers.arxiv_2511_03347.effectiveTermT3`,
  `Papers.arxiv_2511_03347.effectiveDiagSq_coordPartial_eq_sum`,
  `Papers.arxiv_2511_03347.euclideanRowDiv_diffusionMatrix_effectiveOrthogonalSigma_eq_sum`
* `Papers.arxiv_2511_03347.euclideanRowDiv_diagOrthogonal_sq_eq`,
  `Papers.arxiv_2511_03347.euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul`,
  `Papers.arxiv_2511_03347.isReversibleFor_effectiveOrthogonal_langevin`
* `Papers.arxiv_2511_03347.not_effectiveDiagSq_coordPartial_paper_eq`,
  `Papers.arxiv_2511_03347.not_euclideanRowDiv_effectiveOrthogonalSigma_paper_eq`

## Source correspondence

Corresponds to `main.tex` lines `943-1018` (§4.5).

## Formalization Notes

One Case-1 quotient-rule sign error in `arXiv:2511.03347v1` (§4.5) is repaired and disproved on
the smooth uniformly elliptic confining quadratic witness ($d \ge 1$):
* `main.tex:980`, `1011`: quotient rule on $T_2^{\ell j}$ and $B_2$ has a minus sign
  (`effectiveTermT2`, `effectiveDiagSq_coordPartial_eq_sum`), disproving `+`
  (`not_effectiveDiagSq_coordPartial_paper_eq`,
  `not_euclideanRowDiv_effectiveOrthogonalSigma_paper_eq`), while `VeriKlimCond` holds
  (`euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul`).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory
open scoped ContDiff

/-! ### Private analytic helpers -/

private lemma integrable_sum_fn_gen {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fn_gen {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fn_gen s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_integral_partition_and_ratio {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {V W : ℝ → Y → ℝ} {x₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hV_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y ↦ Real.exp (-V x y)) μ)
    (hW_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y ↦ W x y ^ 2 * Real.exp (-V x y)) μ)
    (hV_int : Integrable (fun y ↦ Real.exp (-V x₀ y)) μ)
    (hW_int : Integrable (fun y ↦ W x₀ y ^ 2 * Real.exp (-V x₀ y)) μ)
    (hV'_meas : AEStronglyMeasurable
      (fun y ↦ -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y)) μ)
    (hW'_meas : AEStronglyMeasurable (fun y ↦ (deriv (fun z ↦ W z y ^ 2) x₀ -
      W x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) * Real.exp (-V x₀ y)) μ)
    (hV_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun z ↦ V z y) x)
    (hW_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun z ↦ W z y) x)
    {bZ bI : Y → ℝ} (hbZ_int : Integrable bZ μ) (hbI_int : Integrable bI μ)
    (hbZ : ∀ y, ∀ x ∈ s, ‖-deriv (fun z ↦ V z y) x * Real.exp (-V x y)‖ ≤ bZ y)
    (hbI : ∀ y, ∀ x ∈ s, ‖(deriv (fun z ↦ W z y ^ 2) x -
      W x y ^ 2 * deriv (fun z ↦ V z y) x) * Real.exp (-V x y)‖ ≤ bI y)
    (hZ_ne : (∫ y, Real.exp (-V x₀ y) ∂μ) ≠ 0) :
    let Z : ℝ → ℝ := fun x ↦ ∫ y, Real.exp (-V x y) ∂μ
    let I : ℝ → ℝ := fun x ↦ ∫ y, W x y ^ 2 * Real.exp (-V x y) ∂μ
    HasDerivAt Z (∫ y, -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y) ∂μ) x₀ ∧
      HasDerivAt I (∫ y, (deriv (fun z ↦ W z y ^ 2) x₀ - W x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) *
        Real.exp (-V x₀ y) ∂μ) x₀ ∧
      HasDerivAt (fun x ↦ (Z x)⁻¹ * I x)
        ((Z x₀)⁻¹ * (∫ y, (deriv (fun z ↦ W z y ^ 2) x₀ - W x₀ y ^ 2 * deriv (fun z ↦ V z y) x₀) *
          Real.exp (-V x₀ y) ∂μ) - ((Z x₀)⁻¹ * I x₀) *
          ((∫ y, -deriv (fun z ↦ V z y) x₀ * Real.exp (-V x₀ y) ∂μ) / Z x₀)) x₀ := by
  intro Z I
  have hZ_pt : ∀ y, ∀ x ∈ s, HasDerivAt (fun z ↦ Real.exp (-V z y))
      (-deriv (fun z ↦ V z y) x * Real.exp (-V x y)) x := fun y x hx ↦ by
    have hd : HasDerivAt (fun z ↦ -V z y) (-deriv (fun z ↦ V z y) x) x :=
      (hV_diff y x hx).hasDerivAt.neg
    convert HasDerivAt.exp hd using 1; ring
  have hI_pt : ∀ y, ∀ x ∈ s, HasDerivAt (fun z ↦ W z y ^ 2 * Real.exp (-V z y))
      ((deriv (fun z ↦ W z y ^ 2) x - W x y ^ 2 * deriv (fun z ↦ V z y) x) *
        Real.exp (-V x y)) x := fun y x hx ↦ by
    have hdW2 : HasDerivAt (fun z ↦ W z y ^ 2) (deriv (fun z ↦ W z y ^ 2) x) x :=
      ((hW_diff y x hx).pow 2).hasDerivAt
    convert hdW2.fun_mul (hZ_pt y x hx) using 1; ring
  have hZ_der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hV_meas hV_int hV'_meas
    (Filter.Eventually.of_forall hbZ) hbZ_int (Filter.Eventually.of_forall hZ_pt)).2
  have hI_der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hW_meas hW_int hW'_meas
    (Filter.Eventually.of_forall hbI) hbI_int (Filter.Eventually.of_forall hI_pt)).2
  refine ⟨hZ_der, hI_der, ?_⟩
  convert (HasDerivAt.fun_inv hZ_der hZ_ne).fun_mul hI_der using 1
  dsimp only [Z, I]; field_simp [hZ_ne]; ring

private lemma integral_sq_mul_exp_neg_half_sq :
    ∫ y : ℝ, Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring

/-! ### Section 4.5: Higher-dimensional $U\Lambda U^\top$ Klimontovich preservation and erratum -/

/-- Orthogonal-diagonalized volatility family $\sigma_1(\mathbf{x}, \mathbf{y}) =
U\,\Lambda(\mathbf{x}, \mathbf{y})\,U^\top$. -/
def diagOrthogonalMatrix {d m : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (Λ x y) * U.transpose

/-- Definitional function equality for `diagOrthogonalMatrix`. -/
theorem diagOrthogonalMatrix_def {d m : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) :
    diagOrthogonalMatrix U Λ = fun x y ↦ U * Matrix.diagonal (Λ x y) * U.transpose := by rfl

/-- Pointwise evaluation of `diagOrthogonalMatrix`. -/
@[simp, grind =] theorem diagOrthogonalMatrix_apply {d m : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    diagOrthogonalMatrix U Λ x y = U * Matrix.diagonal (Λ x y) * U.transpose := by rfl

private lemma mul_diagonal_mul_transpose_entry {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (i j : Fin d) :
    (U * Matrix.diagonal v * U.transpose) i j = ∑ ℓ : Fin d, U i ℓ * v ℓ * U j ℓ := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma mul_diagonal_mul_transpose_sq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Fin d → ℝ) :
    (U * Matrix.diagonal v * U.transpose) * (U * Matrix.diagonal v * U.transpose).transpose =
      U * Matrix.diagonal (fun ℓ ↦ v ℓ ^ 2) * U.transpose := by
  have hUtU : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hsym : (U * Matrix.diagonal v * U.transpose).transpose =
      U * Matrix.diagonal v * U.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hsym]
  have hmid : (U * Matrix.diagonal v * U.transpose) * (U * Matrix.diagonal v * U.transpose) =
      U * (Matrix.diagonal v * (U.transpose * U) * Matrix.diagonal v) * U.transpose := by
    simp only [Matrix.mul_assoc]
  rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hsq : (fun ℓ ↦ v ℓ * v ℓ) = fun ℓ ↦ v ℓ ^ 2 := funext fun ℓ ↦ (sq _).symm
  rw [hsq]

/-- Higher-dimensional marginal partition function
$Z_V(\mathbf{x}) := \int_{\mathbb{R}^m} \exp(-V(\mathbf{x}, \mathbf{y}))\,d\mathbf{y}$. -/
noncomputable def avgPartitionZ {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ := ∫ y : Fin m → ℝ, Real.exp (-V x y)

/-- Definitional function equality for `avgPartitionZ`. -/
theorem avgPartitionZ_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) :
    avgPartitionZ V = fun x ↦ ∫ y : Fin m → ℝ, Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `avgPartitionZ`. -/
@[simp, grind =] theorem avgPartitionZ_apply {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin d → ℝ) : avgPartitionZ V x = ∫ y : Fin m → ℝ, Real.exp (-V x y) := by rfl

/-- `avgPartitionZ` is always nonnegative. -/
theorem avgPartitionZ_nonneg {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (x : Fin d → ℝ) :
    0 ≤ avgPartitionZ V x := integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Averaged $\ell$-th squared eigenvalue $\bar{\Lambda}_\ell^2(\mathbf{x}) := Z_V(\mathbf{x})^{-1}
\int_{\mathbb{R}^m} \Lambda_\ell(\mathbf{x}, \mathbf{y})^2 e^{-V(\mathbf{x}, \mathbf{y})}\,
d\mathbf{y}$. -/
noncomputable def effectiveDiagSq {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ : Fin d) : ℝ :=
  (avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ, Λ x y ℓ ^ 2 * Real.exp (-V x y)

/-- Definitional function equality for `effectiveDiagSq`. -/
theorem effectiveDiagSq_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) : effectiveDiagSq V Λ = fun x ℓ ↦
    (avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ, Λ x y ℓ ^ 2 * Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `effectiveDiagSq`. -/
@[simp, grind =] theorem effectiveDiagSq_apply {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ : Fin d) :
    effectiveDiagSq V Λ x ℓ =
      (avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ, Λ x y ℓ ^ 2 * Real.exp (-V x y) := by rfl

/-- `effectiveDiagSq` is unconditionally nonnegative. -/
theorem effectiveDiagSq_nonneg {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ : Fin d) :
    0 ≤ effectiveDiagSq V Λ x ℓ :=
  mul_nonneg (inv_nonneg.mpr (avgPartitionZ_nonneg V x))
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Effective orthogonal volatility matrix $\bar{\sigma}_1(\mathbf{x}) := U\,\mathrm{diag}
\bigl(\sqrt{\bar{\Lambda}_\ell^2(\mathbf{x})}\bigr)_{\ell=1}^d\,U^\top$. -/
noncomputable def effectiveOrthogonalSigma {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U * Matrix.diagonal (fun ℓ ↦ Real.sqrt (effectiveDiagSq V Λ x ℓ)) * U.transpose

/-- Definitional function equality for `effectiveOrthogonalSigma`. -/
theorem effectiveOrthogonalSigma_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) :
    effectiveOrthogonalSigma V U Λ = fun x ↦
      U * Matrix.diagonal (fun ℓ ↦ Real.sqrt (effectiveDiagSq V Λ x ℓ)) * U.transpose := by rfl

/-- Pointwise evaluation of `effectiveOrthogonalSigma`. -/
@[simp, grind =] theorem effectiveOrthogonalSigma_apply {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (U : Matrix (Fin d) (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    effectiveOrthogonalSigma V U Λ x =
      U * Matrix.diagonal (fun ℓ ↦ Real.sqrt (effectiveDiagSq V Λ x ℓ)) * U.transpose := by rfl

/-- `effectiveOrthogonalSigma` is symmetric. -/
theorem effectiveOrthogonalSigma_transpose {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (U : Matrix (Fin d) (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    (effectiveOrthogonalSigma V U Λ x).transpose = effectiveOrthogonalSigma V U Λ x := by
  simp [effectiveOrthogonalSigma_apply, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact averaged diffusion tensor formula $\bar{\sigma}_1\bar{\sigma}_1^\top =
U\,\mathrm{diag}(\bar{\Lambda}_\ell^2)\,U^\top$ for orthogonal $U$. -/
theorem diffusionMatrix_effectiveOrthogonalSigma {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    diffusionMatrix (effectiveOrthogonalSigma V U Λ) x =
      U * Matrix.diagonal (effectiveDiagSq V Λ x) * U.transpose := by
  rw [diffusionMatrix_apply, effectiveOrthogonalSigma_apply, mul_diagonal_mul_transpose_sq hU]
  have hsq : (fun ℓ ↦ Real.sqrt (effectiveDiagSq V Λ x ℓ) ^ 2) = effectiveDiagSq V Λ x :=
    funext fun ℓ ↦ Real.sq_sqrt (effectiveDiagSq_nonneg V Λ x ℓ)
  rw [hsq]

open scoped Matrix.Norms.Elementwise in
/-- Bochner matrix integral identity (`main.tex:952` and `962`): for $U \in \mathrm{O}(d)$,
$\bar{\sigma}_1(\mathbf{x})\bar{\sigma}_1(\mathbf{x})^\top = Z_V(\mathbf{x})^{-1} \int
e^{-V(\mathbf{x}, \mathbf{y})}\,\sigma_1(\mathbf{x}, \mathbf{y}) \sigma_1(\mathbf{x},
\mathbf{y})^\top\,d\mathbf{y}$. -/
theorem diffusionMatrix_effectiveOrthogonalSigma_eq_integral {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ)
    (hint : ∀ ℓ : Fin d,
      Integrable (fun y : Fin m → ℝ ↦ Λ x y ℓ ^ 2 * Real.exp (-V x y)) volume) :
    effectiveOrthogonalSigma V U Λ x * (effectiveOrthogonalSigma V U Λ x).transpose =
      (avgPartitionZ V x)⁻¹ • ∫ y : Fin m → ℝ, Real.exp (-V x y) •
        (diagOrthogonalMatrix U Λ x y * (diagOrthogonalMatrix U Λ x y).transpose) := by
  have hbasis : ∀ v : Fin d → ℝ, U * Matrix.diagonal v * U.transpose =
      ∑ ℓ : Fin d, v ℓ • (U * Matrix.diagonal (Pi.single ℓ (1 : ℝ)) * U.transpose) := fun v ↦ by
    have hdiag : Matrix.diagonal v = ∑ ℓ : Fin d, v ℓ • Matrix.diagonal (Pi.single ℓ (1 : ℝ)) := by
      ext i j; rw [Matrix.diagonal_apply, Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_apply]
      · simp [hij]
    rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hintegrand : (fun y : Fin m → ℝ ↦ Real.exp (-V x y) •
      (diagOrthogonalMatrix U Λ x y * (diagOrthogonalMatrix U Λ x y).transpose)) =
      fun y : Fin m → ℝ ↦ ∑ ℓ : Fin d, (Λ x y ℓ ^ 2 * Real.exp (-V x y)) •
        (U * Matrix.diagonal (Pi.single ℓ (1 : ℝ)) * U.transpose) := by
    ext y i j
    rw [diagOrthogonalMatrix_apply, mul_diagonal_mul_transpose_sq hU, hbasis, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; simp [smul_eq_mul]; ring
  have hsum_int : (∫ y : Fin m → ℝ, Real.exp (-V x y) •
      (diagOrthogonalMatrix U Λ x y * (diagOrthogonalMatrix U Λ x y).transpose)) =
      ∑ ℓ : Fin d, (∫ y : Fin m → ℝ, Λ x y ℓ ^ 2 * Real.exp (-V x y)) •
        (U * Matrix.diagonal (Pi.single ℓ (1 : ℝ)) * U.transpose) := by
    rw [hintegrand, integral_sum_fn_gen Finset.univ fun ℓ _ ↦ (hint ℓ).smul_const _]
    exact Finset.sum_congr rfl fun ℓ _ ↦ integral_smul_const _ _
  rw [← diffusionMatrix_apply, diffusionMatrix_effectiveOrthogonalSigma V hU Λ x, hsum_int,
    Finset.smul_sum, hbasis]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [smul_smul, effectiveDiagSq_apply]

/-- First split term $T_1^{\ell j}(\mathbf{x}) := Z_V(\mathbf{x})^{-1} \int_{\mathbb{R}^m}
\partial_{x_j}(\Lambda_{\ell}^2(\mathbf{x}, \mathbf{y})) e^{-V(\mathbf{x}, \mathbf{y})}\,
d\mathbf{y}$. -/
noncomputable def effectiveTermT1 {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ j : Fin d) : ℝ :=
  (avgPartitionZ V x)⁻¹ *
    ∫ y : Fin m → ℝ, coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x * Real.exp (-V x y)

/-- Definitional function equality for `effectiveTermT1`. -/
theorem effectiveTermT1_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) : effectiveTermT1 V Λ = fun x ℓ j ↦
    (avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ,
      coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x * Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `effectiveTermT1`. -/
@[simp, grind =] theorem effectiveTermT1_apply {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ j : Fin d) :
    effectiveTermT1 V Λ x ℓ j = (avgPartitionZ V x)⁻¹ *
      ∫ y : Fin m → ℝ, coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x * Real.exp (-V x y) := by rfl

/-- Second split term (repaired sign vs `main.tex:980`):
$T_2^{\ell j}(\mathbf{x}) := -\frac{\partial_{x_j} Z_V(\mathbf{x})}{Z_V(\mathbf{x})}
\bar{\Lambda}_\ell^2(\mathbf{x})$. -/
noncomputable def effectiveTermT2 {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ j : Fin d) : ℝ :=
  -(coordPartial j (avgPartitionZ V) x / avgPartitionZ V x) * effectiveDiagSq V Λ x ℓ

/-- Definitional function equality for `effectiveTermT2`. -/
theorem effectiveTermT2_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) : effectiveTermT2 V Λ = fun x ℓ j ↦
    -(coordPartial j (avgPartitionZ V) x / avgPartitionZ V x) * effectiveDiagSq V Λ x ℓ := by rfl

/-- Pointwise evaluation of `effectiveTermT2`. -/
@[simp, grind =] theorem effectiveTermT2_apply {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ j : Fin d) :
    effectiveTermT2 V Λ x ℓ j =
      -(coordPartial j (avgPartitionZ V) x / avgPartitionZ V x) * effectiveDiagSq V Λ x ℓ := by rfl

/-- Third split term $T_3^{\ell j}(\mathbf{x}) := -Z_V(\mathbf{x})^{-1} \int_{\mathbb{R}^m}
\Lambda_\ell(\mathbf{x}, \mathbf{y})^2 \partial_{x_j} V(\mathbf{x}, \mathbf{y})
e^{-V(\mathbf{x}, \mathbf{y})}\,d\mathbf{y}$. -/
noncomputable def effectiveTermT3 {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ j : Fin d) : ℝ :=
  -(avgPartitionZ V x)⁻¹ *
    ∫ y : Fin m → ℝ, Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y)

/-- Definitional function equality for `effectiveTermT3`. -/
theorem effectiveTermT3_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) : effectiveTermT3 V Λ = fun x ℓ j ↦
    -(avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ,
      Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y) := by rfl

/-- Pointwise evaluation of `effectiveTermT3`. -/
@[simp, grind =] theorem effectiveTermT3_apply {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (ℓ j : Fin d) :
    effectiveTermT3 V Λ x ℓ j = -(avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ,
      Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y) := by rfl

/-- Sharp repair of `main.tex:977-982`: under dominated-convergence Leibniz differentiation along
coordinate $j$ at $\mathbf{x}$, $\partial_{x_j}\bar{\Lambda}_\ell^2(\mathbf{x}) =
T_1^{\ell j}(\mathbf{x}) + T_2^{\ell j}(\mathbf{x}) + T_3^{\ell j}(\mathbf{x})$ with the minus
sign on $T_2^{\ell j}$. -/
theorem effectiveDiagSq_coordPartial_eq_sum {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ}
    {x : Fin d → ℝ} (ℓ j : Fin d) {s : Set ℝ} (hs : s ∈ 𝓝 (x j))
    (hV_meas : ∀ᶠ t in 𝓝 (x j),
      AEStronglyMeasurable (fun y : Fin m → ℝ ↦ Real.exp (-V (Function.update x j t) y)) volume)
    (hΛ_meas : ∀ᶠ t in 𝓝 (x j), AEStronglyMeasurable (fun y : Fin m → ℝ ↦
      Λ (Function.update x j t) y ℓ ^ 2 * Real.exp (-V (Function.update x j t) y)) volume)
    (hV_int : Integrable (fun y : Fin m → ℝ ↦ Real.exp (-V x y)) volume)
    (hΛ_int : Integrable (fun y : Fin m → ℝ ↦ Λ x y ℓ ^ 2 * Real.exp (-V x y)) volume)
    (hV'_meas : AEStronglyMeasurable
      (fun y : Fin m → ℝ ↦ -coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y)) volume)
    (hΛ'_meas : AEStronglyMeasurable (fun y : Fin m → ℝ ↦ (coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x -
      Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x) * Real.exp (-V x y)) volume)
    (hV_diff : ∀ y : Fin m → ℝ, ∀ t ∈ s,
      DifferentiableAt ℝ (fun w ↦ V (Function.update x j w) y) t)
    (hΛ_diff : ∀ y : Fin m → ℝ, ∀ t ∈ s,
      DifferentiableAt ℝ (fun w ↦ Λ (Function.update x j w) y ℓ) t)
    {bZ bI : (Fin m → ℝ) → ℝ} (hbZ_int : Integrable bZ volume) (hbI_int : Integrable bI volume)
    (hbZ : ∀ y : Fin m → ℝ, ∀ t ∈ s, ‖-deriv (fun w ↦ V (Function.update x j w) y) t *
      Real.exp (-V (Function.update x j t) y)‖ ≤ bZ y)
    (hbI : ∀ y : Fin m → ℝ, ∀ t ∈ s, ‖(deriv (fun w ↦ Λ (Function.update x j w) y ℓ ^ 2) t -
      Λ (Function.update x j t) y ℓ ^ 2 * deriv (fun w ↦ V (Function.update x j w) y) t) *
      Real.exp (-V (Function.update x j t) y)‖ ≤ bI y)
    (hT1_int : Integrable
      (fun y : Fin m → ℝ ↦ coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x * Real.exp (-V x y)) volume)
    (hT3_int : Integrable (fun y : Fin m → ℝ ↦
      Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y)) volume)
    (hZ_ne : avgPartitionZ V x ≠ 0) :
    DifferentiableAt ℝ (fun t ↦ effectiveDiagSq V Λ (Function.update x j t) ℓ) (x j) ∧
      coordPartial j (fun z ↦ effectiveDiagSq V Λ z ℓ) x =
        effectiveTermT1 V Λ x ℓ j + effectiveTermT2 V Λ x ℓ j + effectiveTermT3 V Λ x ℓ j := by
  let Vs : ℝ → (Fin m → ℝ) → ℝ := fun t y ↦ V (Function.update x j t) y
  let Ws : ℝ → (Fin m → ℝ) → ℝ := fun t y ↦ Λ (Function.update x j t) y ℓ
  have hVs_x : ∀ y, Vs (x j) y = V x y := fun y ↦ by simp [Vs]
  have hWs_x : ∀ y, Ws (x j) y = Λ x y ℓ := fun y ↦ by simp [Ws]
  have hdV_x : ∀ y, deriv (fun w ↦ Vs w y) (x j) = coordPartial j (fun z ↦ V z y) x :=
    fun y ↦ (coordPartial_eq_deriv_update j (fun z ↦ V z y) x).symm
  have hdW2_x : ∀ y, deriv (fun w ↦ Ws w y ^ 2) (x j) = coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x :=
    fun y ↦ (coordPartial_eq_deriv_update j (fun z ↦ Λ z y ℓ ^ 2) x).symm
  have hV'_meas' : AEStronglyMeasurable
      (fun y ↦ -deriv (fun z ↦ Vs z y) (x j) * Real.exp (-Vs (x j) y)) volume := by
    rw [show (fun y ↦ -deriv (fun z ↦ Vs z y) (x j) * Real.exp (-Vs (x j) y)) =
        fun y ↦ -coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y) from
      funext fun y ↦ by rw [hdV_x, hVs_x]]
    exact hV'_meas
  have hW'_meas' : AEStronglyMeasurable (fun y ↦ (deriv (fun z ↦ Ws z y ^ 2) (x j) -
      Ws (x j) y ^ 2 * deriv (fun z ↦ Vs z y) (x j)) * Real.exp (-Vs (x j) y)) volume := by
    rw [show (fun y ↦ (deriv (fun z ↦ Ws z y ^ 2) (x j) -
          Ws (x j) y ^ 2 * deriv (fun z ↦ Vs z y) (x j)) * Real.exp (-Vs (x j) y)) =
        fun y ↦ (coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x -
          Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x) * Real.exp (-V x y) from
      funext fun y ↦ by rw [hdW2_x, hWs_x, hdV_x, hVs_x]]
    exact hΛ'_meas
  obtain ⟨hZ_der, _, hratio⟩ := hasDerivAt_integral_partition_and_ratio (V := Vs) (W := Ws) hs
    hV_meas hΛ_meas (by simpa [Vs] using hV_int) (by simpa [Vs, Ws] using hΛ_int)
    hV'_meas' hW'_meas' hV_diff hΛ_diff hbZ_int hbI_int hbZ hbI
    (by simpa [Vs, avgPartitionZ_apply] using hZ_ne)
  have hZ_cp : coordPartial j (avgPartitionZ V) x =
      ∫ y : Fin m → ℝ, -deriv (fun z ↦ Vs z y) (x j) * Real.exp (-Vs (x j) y) := by
    rw [coordPartial_eq_deriv_update]; exact hZ_der.deriv
  have hI'_split : (∫ y : Fin m → ℝ, (deriv (fun z ↦ Ws z y ^ 2) (x j) -
        Ws (x j) y ^ 2 * deriv (fun z ↦ Vs z y) (x j)) * Real.exp (-Vs (x j) y)) =
      (∫ y : Fin m → ℝ, coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x * Real.exp (-V x y)) -
        ∫ y : Fin m → ℝ, Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y) := by
    rw [show (fun y : Fin m → ℝ ↦ (deriv (fun z ↦ Ws z y ^ 2) (x j) -
          Ws (x j) y ^ 2 * deriv (fun z ↦ Vs z y) (x j)) * Real.exp (-Vs (x j) y)) =
        fun y ↦ coordPartial j (fun z ↦ Λ z y ℓ ^ 2) x * Real.exp (-V x y) -
          Λ x y ℓ ^ 2 * coordPartial j (fun z ↦ V z y) x * Real.exp (-V x y) from
      funext fun y ↦ by rw [hdW2_x, hWs_x, hdV_x, hVs_x]; ring, integral_sub hT1_int hT3_int]
  change HasDerivAt (fun t ↦ effectiveDiagSq V Λ (Function.update x j t) ℓ) _ (x j) at hratio
  refine ⟨hratio.differentiableAt, ?_⟩
  rw [coordPartial_eq_deriv_update, hratio.deriv, hI'_split, ← hZ_cp]
  simp only [Vs, Ws, Function.update_eq_self, ← avgPartitionZ_apply, effectiveTermT1_apply,
    effectiveTermT2_apply, effectiveTermT3_apply, effectiveDiagSq_apply]; ring

/-- Sharp repair of `main.tex:985-1015`: when `effectiveDiagSq` satisfies the $T_1 + T_2 + T_3$
decomposition and $U \in \mathrm{O}(d)$, the row-wise divergence of
$\bar{\sigma}_1\bar{\sigma}_1^\top$ decomposes as $B_1 + B_2 + B_3$. -/
theorem euclideanRowDiv_diffusionMatrix_effectiveOrthogonalSigma_eq_sum {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hdiff : ∀ ℓ r : Fin d,
      DifferentiableAt ℝ (fun t ↦ effectiveDiagSq V Λ (Function.update x r t) ℓ) (x r))
    (hsplit : ∀ ℓ r : Fin d, coordPartial r (fun z ↦ effectiveDiagSq V Λ z ℓ) x =
      effectiveTermT1 V Λ x ℓ r + effectiveTermT2 V Λ x ℓ r + effectiveTermT3 V Λ x ℓ r)
    (i : Fin d) : euclideanRowDiv (diffusionMatrix (effectiveOrthogonalSigma V U Λ)) x i =
      (∑ ℓ : Fin d, ∑ r : Fin d, U i ℓ * effectiveTermT1 V Λ x ℓ r * U r ℓ) +
        (∑ ℓ : Fin d, ∑ r : Fin d, U i ℓ * effectiveTermT2 V Λ x ℓ r * U r ℓ) +
        (∑ ℓ : Fin d, ∑ r : Fin d, U i ℓ * effectiveTermT3 V Λ x ℓ r * U r ℓ) := by
  rw [euclideanRowDiv_apply]
  have hrow : ∀ r : Fin d,
      coordPartial r (fun z ↦ diffusionMatrix (effectiveOrthogonalSigma V U Λ) z i r) x =
        ∑ ℓ : Fin d, U i ℓ * (effectiveTermT1 V Λ x ℓ r +
          effectiveTermT2 V Λ x ℓ r + effectiveTermT3 V Λ x ℓ r) * U r ℓ := fun r ↦ by
    have hfn : (fun z ↦ diffusionMatrix (effectiveOrthogonalSigma V U Λ) z i r) =
        fun z ↦ ∑ ℓ : Fin d, (U i ℓ * U r ℓ) * effectiveDiagSq V Λ z ℓ := funext fun z ↦ by
      rw [diffusionMatrix_effectiveOrthogonalSigma V hU Λ z, mul_diagonal_mul_transpose_entry]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hfn, coordPartial_eq_deriv_update]
    have hsum_d : HasDerivAt
        (fun t ↦ ∑ ℓ : Fin d, (U i ℓ * U r ℓ) * effectiveDiagSq V Λ (Function.update x r t) ℓ)
        (∑ ℓ : Fin d, (U i ℓ * U r ℓ) *
          deriv (fun t ↦ effectiveDiagSq V Λ (Function.update x r t) ℓ) (x r)) (x r) :=
      HasDerivAt.fun_sum fun ℓ _ ↦ (hdiff ℓ r).hasDerivAt.const_mul (U i ℓ * U r ℓ)
    rw [hsum_d.deriv]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← coordPartial_eq_deriv_update r (fun z ↦ effectiveDiagSq V Λ z ℓ) x, hsplit ℓ r]; ring
  simp_rw [hrow]; rw [Finset.sum_comm]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

/-- General constant-orthogonal diagonal Klimontovich identity: for any $U \in \mathrm{O}(d)$ and
pointwise positive coordinate-differentiable eigenvalues $D_\ell$,
$S(\mathbf{x}) = U\,\mathrm{diag}(\sqrt{D_\ell(\mathbf{x})})\,U^\top$ satisfies
$\nabla\cdot(S S^\top) = 2 S (\nabla \cdot S^\top)$. -/
theorem euclideanRowDiv_diagOrthogonal_sq_eq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (D : (Fin d → ℝ) → Fin d → ℝ)
    {x : Fin d → ℝ} (hD_pos : ∀ ℓ : Fin d, 0 < D x ℓ)
    (hD_diff : ∀ ℓ r : Fin d, DifferentiableAt ℝ (fun t ↦ D (Function.update x r t) ℓ) (x r)) :
    let S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
      fun z ↦ U * Matrix.diagonal (fun ℓ ↦ Real.sqrt (D z ℓ)) * U.transpose
    euclideanRowDiv (diffusionMatrix S) x =
      (2 : ℝ) • (S x *ᵥ euclideanRowDiv (fun z ↦ (S z).transpose) x) := by
  intro S
  have hS_sym : ∀ z, (S z).transpose = S z := fun z ↦ by
    dsimp only [S]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hsq_deriv : ∀ ℓ r : Fin d, HasDerivAt
      (fun t ↦ Real.sqrt (D (Function.update x r t) ℓ) ^ 2)
      (coordPartial r (fun z ↦ D z ℓ) x) (x r) := fun ℓ r ↦ by
    have hev : (fun t ↦ Real.sqrt (D (Function.update x r t) ℓ) ^ 2) =ᶠ[𝓝 (x r)]
        fun t ↦ D (Function.update x r t) ℓ := by
      have hpos_x : 0 < D (Function.update x r (x r)) ℓ := by simpa using hD_pos ℓ
      filter_upwards [(hD_diff ℓ r).continuousAt.eventually (Ioi_mem_nhds hpos_x)] with t ht
      exact Real.sq_sqrt ht.le
    rw [coordPartial_eq_deriv_update]; exact (hD_diff ℓ r).hasDerivAt.congr_of_eventuallyEq hev
  have hsqrt_deriv : ∀ ℓ r : Fin d, HasDerivAt (fun t ↦ Real.sqrt (D (Function.update x r t) ℓ))
      (coordPartial r (fun z ↦ D z ℓ) x / (2 * Real.sqrt (D x ℓ))) (x r) := fun ℓ r ↦ by
    rw [coordPartial_eq_deriv_update]
    simpa [Function.update_eq_self] using
      HasDerivAt.sqrt (hD_diff ℓ r).hasDerivAt (by simpa using (hD_pos ℓ).ne')
  have hlhs : ∀ i : Fin d, euclideanRowDiv (diffusionMatrix S) x i =
      ∑ ℓ : Fin d, ∑ r : Fin d, U i ℓ * U r ℓ * coordPartial r (fun z ↦ D z ℓ) x := fun i ↦ by
    rw [euclideanRowDiv_apply]
    have hrow : ∀ r : Fin d, coordPartial r (fun z ↦ diffusionMatrix S z i r) x =
        ∑ ℓ : Fin d, U i ℓ * U r ℓ * coordPartial r (fun z ↦ D z ℓ) x := fun r ↦ by
      have hfn : (fun z ↦ diffusionMatrix S z i r) =
          fun z ↦ ∑ ℓ : Fin d, (U i ℓ * U r ℓ) * Real.sqrt (D z ℓ) ^ 2 := funext fun z ↦ by
        dsimp only [S]; rw [diffusionMatrix_apply, mul_diagonal_mul_transpose_sq hU,
          mul_diagonal_mul_transpose_entry]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [hfn, coordPartial_eq_deriv_update]
      exact (HasDerivAt.fun_sum fun ℓ _ ↦ (hsq_deriv ℓ r).const_mul (U i ℓ * U r ℓ)).deriv
    simp_rw [hrow]; exact Finset.sum_comm
  have hdiv_S : ∀ j : Fin d, euclideanRowDiv (fun z ↦ (S z).transpose) x j = ∑ r : Fin d,
      ∑ ℓ' : Fin d, (U j ℓ' * U r ℓ') *
        (coordPartial r (fun z ↦ D z ℓ') x / (2 * Real.sqrt (D x ℓ'))) := fun j ↦ by
    rw [euclideanRowDiv_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfn : (fun z ↦ (S z).transpose j r) =
        fun z ↦ ∑ ℓ' : Fin d, (U j ℓ' * U r ℓ') * Real.sqrt (D z ℓ') := funext fun z ↦ by
      rw [hS_sym z]; dsimp only [S]; rw [mul_diagonal_mul_transpose_entry]
      exact Finset.sum_congr rfl fun ℓ' _ ↦ by ring
    rw [hfn, coordPartial_eq_deriv_update]
    exact (HasDerivAt.fun_sum fun ℓ' _ ↦ (hsqrt_deriv ℓ' r).const_mul (U j ℓ' * U r ℓ')).deriv
  have hUtU : ∀ ℓ ℓ' : Fin d, ∑ j : Fin d, U j ℓ * U j ℓ' = if ℓ = ℓ' then 1 else 0 := by
    intro ℓ ℓ'; simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU) ℓ) ℓ'
  ext i; rw [hlhs i, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hS_row : ∀ j : Fin d, S x i j = ∑ ℓ : Fin d, U i ℓ * Real.sqrt (D x ℓ) * U j ℓ :=
    fun j ↦ by dsimp only [S]; rw [mul_diagonal_mul_transpose_entry]
  simp_rw [hS_row, hdiv_S, Finset.sum_mul, Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hr_sum : (∑ j : Fin d, ∑ r : Fin d, ∑ ℓ' : Fin d, 2 *
      ((U i ℓ * Real.sqrt (D x ℓ) * U j ℓ) * (U j ℓ' * U r ℓ' *
      (coordPartial r (fun z ↦ D z ℓ') x / (2 * Real.sqrt (D x ℓ')))))) = ∑ r : Fin d,
      ∑ ℓ' : Fin d, 2 * (U i ℓ * Real.sqrt (D x ℓ) * U r ℓ' *
      (coordPartial r (fun z ↦ D z ℓ') x / (2 * Real.sqrt (D x ℓ')))) *
      (∑ j : Fin d, U j ℓ * U j ℓ') := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hr_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcollapse : (∑ ℓ' : Fin d, 2 * (U i ℓ * Real.sqrt (D x ℓ) * U r ℓ' *
      (coordPartial r (fun z ↦ D z ℓ') x / (2 * Real.sqrt (D x ℓ')))) *
      (∑ j : Fin d, U j ℓ * U j ℓ')) = 2 * (U i ℓ * Real.sqrt (D x ℓ) * U r ℓ *
      (coordPartial r (fun z ↦ D z ℓ) x / (2 * Real.sqrt (D x ℓ)))) := by simp_rw [hUtU]; simp
  rw [hcollapse]; field_simp [(Real.sqrt_pos.mpr (hD_pos ℓ)).ne']

/-- Preservation of `VeriKlimCond` (`main.tex:966`) for `effectiveOrthogonalSigma V U Λ`:
$\nabla\cdot(\bar{\sigma}_1\bar{\sigma}_1^\top) = 2\bar{\sigma}_1(\nabla\cdot\bar{\sigma}_1^\top)$.
-/
theorem euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) {x : Fin d → ℝ}
    (hD_pos : ∀ ℓ : Fin d, 0 < effectiveDiagSq V Λ x ℓ)
    (hD_diff : ∀ ℓ r : Fin d,
      DifferentiableAt ℝ (fun t ↦ effectiveDiagSq V Λ (Function.update x r t) ℓ) (x r)) :
    euclideanRowDiv (diffusionMatrix (effectiveOrthogonalSigma V U Λ)) x =
      (2 : ℝ) • (effectiveOrthogonalSigma V U Λ x *ᵥ
        euclideanRowDiv (fun z ↦ (effectiveOrthogonalSigma V U Λ z).transpose) x) :=
  euclideanRowDiv_diagOrthogonal_sq_eq hU (effectiveDiagSq V Λ) hD_pos hD_diff

/-- Equivalent `noiseDriftCorrection` form of `VeriKlimCond`. -/
theorem noiseDriftCorrection_effectiveOrthogonalSigma_eq {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) {x : Fin d → ℝ}
    (hD_pos : ∀ ℓ : Fin d, 0 < effectiveDiagSq V Λ x ℓ)
    (hD_diff : ∀ ℓ r : Fin d,
      DifferentiableAt ℝ (fun t ↦ effectiveDiagSq V Λ (Function.update x r t) ℓ) (x r)) :
    noiseDriftCorrection (effectiveOrthogonalSigma V U Λ) x =
      effectiveOrthogonalSigma V U Λ x *ᵥ
        euclideanRowDiv (fun z ↦ (effectiveOrthogonalSigma V U Λ z).transpose) x := by
  have hk := euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul V hU Λ hD_pos hD_diff
  ext i; have hki := congrFun hk i
  simp only [noiseDriftCorrection_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hki ⊢
  rw [hki]; ring

/-- Under smooth positive averaged eigenvalues and marginal partition function, the averaged
Klimontovich generator `langevinLambdaGenerator 1 (-ln Z_V) (effectiveOrthogonalSigma V U Λ)` is
reversible on $C_c^\infty(\mathbb{R}^d)$ with respect to
$Z_{\mathrm{eff}}^{-1} Z_V(\mathbf{x})\,d\mathbf{x}$. -/
theorem isReversibleFor_effectiveOrthogonal_langevin {d m : ℕ} {Z_eff : ℝ}
    (hZ_eff : 0 < Z_eff) (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ)
    (hZ_pos : ∀ x, 0 < avgPartitionZ V x)
    (hZ_c2 : ContDiff ℝ 2 (fun x ↦ -Real.log (avgPartitionZ V x)))
    (hD_pos : ∀ x ℓ, 0 < effectiveDiagSq V Λ x ℓ)
    (hD_c2 : ∀ ℓ : Fin d, ContDiff ℝ 2 (fun x ↦ effectiveDiagSq V Λ x ℓ)) :
    IsReversibleFor (langevinLambdaGenerator 1 (fun x ↦ -Real.log (avgPartitionZ V x))
        (effectiveOrthogonalSigma V U Λ)) (smoothCompactSupport d)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Z_eff⁻¹ * avgPartitionZ V x))) := by
  have hle1 : (1 : ℕ∞ω) ≤ 2 := by decide
  have hσ_c1 : ∀ i j : Fin d,
      ContDiff ℝ 1 (fun x ↦ effectiveOrthogonalSigma V U Λ x i j) := fun i j ↦ by
    have heq : (fun x ↦ effectiveOrthogonalSigma V U Λ x i j) =
        fun x ↦ ∑ ℓ : Fin d, U i ℓ * Real.sqrt (effectiveDiagSq V Λ x ℓ) * U j ℓ :=
      funext fun x ↦ by rw [effectiveOrthogonalSigma_apply, mul_diagonal_mul_transpose_entry]
    rw [heq]; exact (ContDiff.sum fun ℓ _ ↦ (contDiff_const.mul
      (ContDiff.sqrt (hD_c2 ℓ) (fun x ↦ (hD_pos x ℓ).ne'))).mul contDiff_const).of_le hle1
  have hD_diff : ∀ (x : Fin d → ℝ) (ℓ r : Fin d),
      DifferentiableAt ℝ (fun t ↦ effectiveDiagSq V Λ (Function.update x r t) ℓ) (x r) :=
    fun x ℓ r ↦ (((hD_c2 ℓ).differentiable (by decide)).comp
      (differentiable_update_coord x r)).differentiableAt
  have heq_w : (fun x ↦ ENNReal.ofReal (Z_eff⁻¹ * avgPartitionZ V x)) =
      fun x ↦ ENNReal.ofReal (Z_eff⁻¹ * Real.exp (-(-Real.log (avgPartitionZ V x)))) :=
    funext fun x ↦ by rw [neg_neg, Real.exp_log (hZ_pos x)]
  rw [heq_w]
  exact isReversibleFor_langevin_klimontovich_of_cond hZ_eff (hZ_c2.of_le hle1) hσ_c1
    (fun x ↦ euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul V hU Λ (hD_pos x) (hD_diff x))

private noncomputable def quadPot (d m : ℕ) (x : Fin d → ℝ) (y : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ j : Fin m, y j ^ 2)

private lemma hasDerivAt_quad_sumSq {d : ℕ} (x : Fin d → ℝ) (r : Fin d) :
    HasDerivAt (fun t ↦ ∑ i : Fin d, (Function.update x r t) i ^ 2) (2 * x r) (x r) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), HasDerivAt
      (fun t ↦ (Function.update x r t) i ^ 2) (if i = r then 2 * x r else 0) (x r) := by
    intro i _; by_cases hi : i = r
    · subst hi
      have hev : (fun t : ℝ ↦ (Function.update x i t) i ^ 2) =ᶠ[𝓝 (x i)] fun t ↦ t ^ 2 :=
        Filter.Eventually.of_forall fun t ↦ by simp
      simpa using (hasDerivAt_pow 2 (x i)).congr_of_eventuallyEq hev
    · have hev : (fun t : ℝ ↦ (Function.update x r t) i ^ 2) =ᶠ[𝓝 (x r)] fun _ ↦ x i ^ 2 :=
        Filter.Eventually.of_forall fun t ↦ by simp [hi]
      simpa [hi] using (hasDerivAt_const (x r) (x i ^ 2)).congr_of_eventuallyEq hev
  convert HasDerivAt.fun_sum hterm using 1; simp

private lemma avgPartitionZ_quadratic {d m : ℕ} (x : Fin d → ℝ) :
    avgPartitionZ (quadPot d m) x =
      Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) * Real.sqrt (2 * Real.pi) ^ m := by
  have hfn : (fun y : Fin m → ℝ ↦ Real.exp (-quadPot d m x y)) =
      fun y ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) *
        ∏ j : Fin m, Real.exp (-(1 / 2 : ℝ) * y j ^ 2) := funext fun y ↦ by
    dsimp only [quadPot]; rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]; congr 1; ring
  rw [avgPartitionZ_apply, hfn, integral_const_mul,
    integral_fintype_prod_volume_eq_pow (ι := Fin m)
      (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)),
    integral_sq_mul_exp_neg_half_sq, Fintype.card_fin]

private lemma avgPartitionZ_quadratic_pos {d m : ℕ} (x : Fin d → ℝ) :
    0 < avgPartitionZ (quadPot d m) x := by
  rw [avgPartitionZ_quadratic]
  exact mul_pos (Real.exp_pos _) (pow_pos (Real.sqrt_pos.mpr (by positivity)) m)

private lemma coordPartial_avgPartitionZ_quadratic_div {d m : ℕ} (x : Fin d → ℝ) (r : Fin d) :
    coordPartial r (avgPartitionZ (quadPot d m)) x / avgPartitionZ (quadPot d m) x = -x r := by
  have heq : avgPartitionZ (quadPot d m) =
      fun u ↦ Real.sqrt (2 * Real.pi) ^ m * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, u i ^ 2) :=
    funext fun u ↦ by rw [avgPartitionZ_quadratic, mul_comm]
  have hcp : coordPartial r (avgPartitionZ (quadPot d m)) x =
      -x r * avgPartitionZ (quadPot d m) x := by
    rw [coordPartial_eq_deriv_update, heq]
    have hd := (HasDerivAt.exp ((hasDerivAt_quad_sumSq x r).const_mul (-(1 / 2 : ℝ)))).const_mul
      (Real.sqrt (2 * Real.pi) ^ m)
    rw [hd.deriv, Function.update_eq_self]; dsimp only; ring
  rw [hcp, mul_div_cancel_right₀ _ (avgPartitionZ_quadratic_pos x).ne']

private lemma effectiveDiagSq_quad_eq_one {d m : ℕ} (z : Fin d → ℝ) (ℓ : Fin d) :
    effectiveDiagSq (quadPot d m) (fun _ _ _ ↦ 1) z ℓ = 1 := by
  have hcongr : (fun y : Fin m → ℝ ↦ (1 : ℝ) ^ 2 * Real.exp (-quadPot d m z y)) =
      fun y ↦ Real.exp (-quadPot d m z y) := funext fun _ ↦ by norm_num
  rw [effectiveDiagSq_apply, hcongr, ← avgPartitionZ_apply (quadPot d m) z,
    inv_mul_cancel₀ (avgPartitionZ_quadratic_pos z).ne']

private lemma effectiveTermT3_quad_zero {d m : ℕ} [NeZero d] :
    effectiveTermT3 (quadPot d m) (fun _ _ _ ↦ 1) (fun _ ↦ 1) 0 0 = -1 := by
  let x : Fin d → ℝ := fun _ ↦ 1
  have hdV : ∀ y : Fin m → ℝ, coordPartial 0 (fun z ↦ quadPot d m z y) x = 1 := fun y ↦ by
    rw [coordPartial_eq_deriv_update]
    have hd := ((hasDerivAt_quad_sumSq x 0).add_const (∑ j : Fin m, y j ^ 2)).const_mul (1 / 2 : ℝ)
    simpa [quadPot, x, Function.update_eq_self] using hd.deriv
  have hcongr : (fun y : Fin m → ℝ ↦ (1 : ℝ) ^ 2 * coordPartial 0 (fun z ↦ quadPot d m z y) x *
      Real.exp (-quadPot d m x y)) = fun y ↦ Real.exp (-quadPot d m x y) :=
    funext fun y ↦ by rw [hdV y]; ring
  rw [effectiveTermT3_apply, hcongr, ← avgPartitionZ_apply (quadPot d m) x, neg_mul,
    inv_mul_cancel₀ (avgPartitionZ_quadratic_pos x).ne']

private lemma sum_one_mul_diag {d : ℕ} [NeZero d] (F : Fin d → Fin d → ℝ) :
    (∑ ℓ : Fin d, ∑ r : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) 0 ℓ * F ℓ r *
      (1 : Matrix (Fin d) (Fin d) ℝ) r ℓ) = F 0 0 := by
  rw [Finset.sum_eq_single 0 (fun ℓ _ h0 ↦ by simp [Ne.symm h0]) (by simp),
    Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (by simp)]; simp

/-- Case-1 disproof of `main.tex:980`: for any $d \ge 1$ and $m \in \mathbb{N}$ on the smooth
uniformly elliptic confining quadratic witness
$V(\mathbf{x}, \mathbf{y}) = \frac{1}{2}(\sum_i x_i^2 + \sum_j y_j^2)$, $U = I$, $\Lambda \equiv
1$, the paper's positive-sign $T_2^{00}$ formula for $\partial_{x_0} \bar{\Lambda}_0^2$ fails at
$\mathbf{x} = (1, \dots, 1)$ (LHS is $0$, RHS is $-2$). -/
theorem not_effectiveDiagSq_coordPartial_paper_eq {d m : ℕ} [NeZero d] :
    let V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ :=
      fun x y ↦ (1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ j : Fin m, y j ^ 2)
    let U : Matrix (Fin d) (Fin d) ℝ := 1
    let Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ := fun _ _ _ ↦ 1
    let x : Fin d → ℝ := fun _ ↦ 1
    U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      IsUniformlyElliptic (fun z ↦ diagOrthogonalMatrix U Λ z (fun _ ↦ 0)) ∧
      (∀ z : Fin d → ℝ, 0 < avgPartitionZ V z) ∧
      coordPartial 0 (fun z ↦ effectiveDiagSq V Λ z 0) x ≠
        effectiveTermT1 V Λ x 0 0 +
          (coordPartial 0 (avgPartitionZ V) x / avgPartitionZ V x) * effectiveDiagSq V Λ x 0 +
          effectiveTermT3 V Λ x 0 0 := by
  intro V U Λ x
  have hell : IsUniformlyElliptic (fun z ↦ diagOrthogonalMatrix U Λ z (fun _ ↦ 0)) := by
    have hconst : (fun z : Fin d → ℝ ↦ diagOrthogonalMatrix U Λ z (fun _ ↦ 0)) =
        fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := funext fun z ↦ by
      simp [diagOrthogonalMatrix_apply, U, Λ, Matrix.diagonal_one]
    rw [hconst]; exact isUniformlyElliptic_const_smul_one one_ne_zero
  have hV : V = quadPot d m := rfl
  rw [hV]; refine ⟨OneMemClass.one_mem _, hell, avgPartitionZ_quadratic_pos, ?_⟩
  have hD_fn : (fun z ↦ effectiveDiagSq (quadPot d m) Λ z 0) = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ effectiveDiagSq_quad_eq_one z 0
  have hT1 : effectiveTermT1 (quadPot d m) Λ x 0 0 = 0 := by
    simp [effectiveTermT1_apply, Λ, coordPartial_const]
  rw [hD_fn, coordPartial_const, hT1, effectiveDiagSq_quad_eq_one x 0,
    coordPartial_avgPartitionZ_quadratic_div x 0, effectiveTermT3_quad_zero]
  simp only [x]; norm_num

/-- Case-1 disproof of `main.tex:1011`: on the same smooth uniformly elliptic confining quadratic
witness, the paper's positive-sign $B_1 + B_2 + B_3$ sum fails at $\mathbf{x} = (1, \dots, 1)$
in coordinate $0$ (LHS is $0$, RHS is $-2$), while the repaired identity and `VeriKlimCond` hold. -/
theorem not_euclideanRowDiv_effectiveOrthogonalSigma_paper_eq {d m : ℕ} [NeZero d] :
    let V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ :=
      fun x y ↦ (1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ j : Fin m, y j ^ 2)
    let U : Matrix (Fin d) (Fin d) ℝ := 1
    let Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ := fun _ _ _ ↦ 1
    let x : Fin d → ℝ := fun _ ↦ 1
    euclideanRowDiv (diffusionMatrix (effectiveOrthogonalSigma V U Λ)) x 0 ≠
        (∑ ℓ : Fin d, ∑ r : Fin d, U 0 ℓ * effectiveTermT1 V Λ x ℓ r * U r ℓ) +
          (∑ ℓ : Fin d, ∑ r : Fin d, U 0 ℓ *
            ((coordPartial r (avgPartitionZ V) x / avgPartitionZ V x) *
              effectiveDiagSq V Λ x ℓ) * U r ℓ) +
          (∑ ℓ : Fin d, ∑ r : Fin d, U 0 ℓ * effectiveTermT3 V Λ x ℓ r * U r ℓ) ∧
      euclideanRowDiv (diffusionMatrix (effectiveOrthogonalSigma V U Λ)) x =
        (2 : ℝ) • (effectiveOrthogonalSigma V U Λ x *ᵥ
          euclideanRowDiv (fun z ↦ (effectiveOrthogonalSigma V U Λ z).transpose) x) := by
  intro V U Λ x; have hV : V = quadPot d m := rfl; rw [hV]
  have hS_const : effectiveOrthogonalSigma (quadPot d m) U Λ =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) := funext fun z ↦ by
    dsimp only [Λ]; rw [effectiveOrthogonalSigma_apply]
    simp_rw [effectiveDiagSq_quad_eq_one z, Real.sqrt_one]; simp [U, Matrix.diagonal_one]
  have hM_const : diffusionMatrix (effectiveOrthogonalSigma (quadPot d m) U Λ) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) := funext fun z ↦ by
    rw [hS_const]; simp [diffusionMatrix_apply]
  have hT1 : ∀ ℓ r : Fin d, effectiveTermT1 (quadPot d m) Λ x ℓ r = 0 := fun ℓ r ↦ by
    simp [effectiveTermT1_apply, Λ, coordPartial_const]
  refine ⟨?_, euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul (quadPot d m)
    (OneMemClass.one_mem _) Λ
    (fun ℓ ↦ by rw [effectiveDiagSq_quad_eq_one x ℓ]; exact zero_lt_one) (fun ℓ r ↦ by
      have heq : (fun t ↦ effectiveDiagSq (quadPot d m) Λ (Function.update x r t) ℓ) =
          fun _ ↦ (1 : ℝ) := funext fun t ↦ effectiveDiagSq_quad_eq_one _ ℓ
      rw [heq]; exact differentiableAt_const _)⟩
  rw [hM_const, euclideanRowDiv_const, Pi.zero_apply]
  have hB1 : (∑ ℓ : Fin d, ∑ r : Fin d, U 0 ℓ * effectiveTermT1 (quadPot d m) Λ x ℓ r * U r ℓ) =
      0 := by simp_rw [hT1]; simp
  rw [hB1, sum_one_mul_diag (fun ℓ r ↦
    (coordPartial r (avgPartitionZ (quadPot d m)) x / avgPartitionZ (quadPot d m) x) *
      effectiveDiagSq (quadPot d m) Λ x ℓ),
    sum_one_mul_diag (effectiveTermT3 (quadPot d m) Λ x), effectiveDiagSq_quad_eq_one x 0,
    coordPartial_avgPartitionZ_quadratic_div x 0, effectiveTermT3_quad_zero]
  simp only [x]; norm_num

end Papers.arxiv_2511_03347
end
