module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Cao, Nianyu Yi, "A linear,
   unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV
   approach", arXiv:2503.19424, https://arxiv.org/abs/2503.19424. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spatial Differential Operators, $L^2(\Omega)$ Calculus, and Gauss–Green Identities

Canonical $L^2(\Omega)$ inner products, BDF2 inner-product identities, spatial differential
operators (`gradScalar`, `gradVec`, `divVec`, `laplacianScalar`, `laplacianVec`, `divMat`,
`convectVec`, `gradVecTransposeMul`, `ericksenStress`, `curlNormSq`), the Ericksen stress tensor
identity, and Gauss–Green integration-by-parts identities on `MeasureTheory.GaussGreenBundle`
domains in $\mathbb{R}^d$.

## Main declarations

- `Papers.arxiv_2503_19424.SpaceVec`, `Papers.arxiv_2503_19424.SpaceMat`,
  `Papers.arxiv_2503_19424.basisVec`: canonical Euclidean vector and matrix-field carriers.
- `Papers.arxiv_2503_19424.l2InnerScalar`, `Papers.arxiv_2503_19424.l2NormSqScalar`,
  `Papers.arxiv_2503_19424.l2InnerVec`, `Papers.arxiv_2503_19424.l2NormSqVec`,
  `Papers.arxiv_2503_19424.l2InnerMat`, `Papers.arxiv_2503_19424.l2NormSqMat`:
  $L^2(\Omega)$ inner products and squared norms with backward-Euler and BDF2 identities.
- `Papers.arxiv_2503_19424.gradScalar`, `Papers.arxiv_2503_19424.gradVec`,
  `Papers.arxiv_2503_19424.divVec`, `Papers.arxiv_2503_19424.laplacianScalar`,
  `Papers.arxiv_2503_19424.laplacianVec`, `Papers.arxiv_2503_19424.divMat`,
  `Papers.arxiv_2503_19424.convectVec`, `Papers.arxiv_2503_19424.gradVecTransposeMul`,
  `Papers.arxiv_2503_19424.ericksenStress`, `Papers.arxiv_2503_19424.curlNormSq`:
  spatial differential operators bridged to `gradient`, `MeasureTheory.fderivDivergence`,
  `Laplacian.laplacian`, and `IncompressibleNavierStokes.vecCurl`.
- `Papers.arxiv_2503_19424.divMat_ericksenStress`,
  `Papers.arxiv_2503_19424.l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec`,
  `Papers.arxiv_2503_19424.l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec`,
  `Papers.arxiv_2503_19424.l2InnerVec_convectVec_skew`,
  `Papers.arxiv_2503_19424.curlNormSq_add_divVec_normSq_eq_gradVec_normSq`:
  Ericksen stress decomposition and Gauss–Green integration-by-parts identities.

## Source correspondence

- `review1_SAVFEM4NLCF.tex` (`arXiv:2503.19424`), Sections 1–3:
  - Elastic tensor identity `\eqref{elastic_tensor}`: `divMat_ericksenStress`,
    `gradScalar_ginzburgLandauPotential`.
  - Skew-symmetry `(u · ∇d, w) = ((∇d)^t w, u)` (`\eqref{eq:sav-5}`):
    `inner_convectVec_eq_inner_gradVecTransposeMul`, `l2InnerVec_convectVec_eq`.
  - Backward-Euler & BDF2 identities `\eqref{a-ba}` and `\eqref{ep1}`:
    `scalar_sub_mul_self`, `scalar_bdf2_mul_self`,
    `l2InnerScalar_sub_self`, `l2InnerVec_sub_self`, `l2InnerMat_sub_self`,
    `l2InnerScalar_bdf2_self`, `l2InnerVec_bdf2_self`, `l2InnerMat_bdf2_self`.
  - Curl–divergence–gradient identity (Section 2.2):
    `curlNormSq_add_divVec_normSq_eq_gradVec_normSq`, `curlNormSq_two_eq`, `curlNormSq_three_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_19424

open MeasureTheory Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

/-- Canonical $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev SpaceVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Spatial $d \times d$ tensor/Jacobian field value type. -/
abbrev SpaceMat (d : ℕ) : Type := Fin d → Fin d → ℝ

/-- Standard $j$-th unit coordinate vector $e_j \in \mathbb{R}^d$. -/
abbrev basisVec (d : ℕ) (j : Fin d) : SpaceVec d := EuclideanSpace.single j (1 : ℝ)

lemma basisVec_def (d : ℕ) (j : Fin d) :
    basisVec d j = EuclideanSpace.single j (1 : ℝ) := rfl

section L2InnerAndNorm

variable {d : ℕ} (Ω : Set (SpaceVec d))

/-- Scalar $L^2(\Omega)$ inner product $(f, g)_{L^2(\Omega)} = \int_\Omega f(x) g(x)\,dx$. -/
def l2InnerScalar (f g : SpaceVec d → ℝ) : ℝ :=
  ∫ x in Ω, f x * g x

lemma l2InnerScalar_def (f g : SpaceVec d → ℝ) :
    l2InnerScalar Ω f g = ∫ x in Ω, f x * g x := rfl

/-- Scalar $L^2(\Omega)$ squared norm $\|f\|_{L^2(\Omega)}^2 = \int_\Omega f(x)^2\,dx$. -/
def l2NormSqScalar (f : SpaceVec d → ℝ) : ℝ :=
  ∫ x in Ω, (f x) ^ 2

lemma l2NormSqScalar_def (f : SpaceVec d → ℝ) :
    l2NormSqScalar Ω f = ∫ x in Ω, (f x) ^ 2 := rfl

/-- Vector $L^2(\Omega; \mathbb{R}^d)$ inner product
$(u, v)_{L^2(\Omega)} = \int_\Omega \langle u(x), v(x) \rangle\,dx$. -/
def l2InnerVec (u v : SpaceVec d → SpaceVec d) : ℝ :=
  ∫ x in Ω, ⟪u x, v x⟫

lemma l2InnerVec_def (u v : SpaceVec d → SpaceVec d) :
    l2InnerVec Ω u v = ∫ x in Ω, ⟪u x, v x⟫ := rfl

/-- Vector $L^2(\Omega; \mathbb{R}^d)$ squared norm
$\|u\|_{L^2(\Omega)}^2 = \int_\Omega \|u(x)\|^2\,dx$. -/
def l2NormSqVec (u : SpaceVec d → SpaceVec d) : ℝ :=
  ∫ x in Ω, ‖u x‖ ^ 2

lemma l2NormSqVec_def (u : SpaceVec d → SpaceVec d) :
    l2NormSqVec Ω u = ∫ x in Ω, ‖u x‖ ^ 2 := rfl

/-- Tensor $L^2(\Omega; \mathbb{R}^{d \times d})$ inner product
$(A, B)_{L^2(\Omega)} = \int_\Omega \sum_{i,j} A_{ij}(x) B_{ij}(x)\,dx$. -/
def l2InnerMat (A B : SpaceVec d → SpaceMat d) : ℝ :=
  ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, A x i j * B x i j

lemma l2InnerMat_def (A B : SpaceVec d → SpaceMat d) :
    l2InnerMat Ω A B = ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, A x i j * B x i j := rfl

/-- Tensor $L^2(\Omega; \mathbb{R}^{d \times d})$ squared Frobenius norm
$\|A\|_{L^2(\Omega)}^2 = \int_\Omega \sum_{i,j} A_{ij}(x)^2\,dx$. -/
def l2NormSqMat (A : SpaceVec d → SpaceMat d) : ℝ :=
  ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (A x i j) ^ 2

lemma l2NormSqMat_def (A : SpaceVec d → SpaceMat d) :
    l2NormSqMat Ω A = ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (A x i j) ^ 2 := rfl

theorem l2NormSqScalar_nonneg (f : SpaceVec d → ℝ) : 0 ≤ l2NormSqScalar Ω f :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem l2NormSqVec_nonneg (u : SpaceVec d → SpaceVec d) : 0 ≤ l2NormSqVec Ω u :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem l2NormSqMat_nonneg (A : SpaceVec d → SpaceMat d) : 0 ≤ l2NormSqMat Ω A :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem l2InnerScalar_comm (f g : SpaceVec d → ℝ) :
    l2InnerScalar Ω f g = l2InnerScalar Ω g f := by
  simp only [l2InnerScalar_def, mul_comm]

theorem l2InnerVec_comm (u v : SpaceVec d → SpaceVec d) :
    l2InnerVec Ω u v = l2InnerVec Ω v u := by
  simp only [l2InnerVec_def, real_inner_comm]

theorem l2InnerMat_comm (A B : SpaceVec d → SpaceMat d) :
    l2InnerMat Ω A B = l2InnerMat Ω B A := by
  simp only [l2InnerMat_def, mul_comm]

theorem l2InnerScalar_self (f : SpaceVec d → ℝ) :
    l2InnerScalar Ω f f = l2NormSqScalar Ω f := by
  simp only [l2InnerScalar_def, l2NormSqScalar_def, sq]

theorem l2InnerVec_self (u : SpaceVec d → SpaceVec d) :
    l2InnerVec Ω u u = l2NormSqVec Ω u := by
  simp only [l2InnerVec_def, l2NormSqVec_def, real_inner_self_eq_norm_sq]

theorem l2InnerMat_self (A : SpaceVec d → SpaceMat d) :
    l2InnerMat Ω A A = l2NormSqMat Ω A := by
  simp only [l2InnerMat_def, l2NormSqMat_def, sq]

/-- Pointwise backward-Euler identity $(a - b) a = \frac{1}{2}(a^2 - b^2 + (a - b)^2)$. -/
theorem scalar_sub_mul_self (a b : ℝ) :
    (a - b) * a = (1 / 2 : ℝ) * (a ^ 2 - b ^ 2 + (a - b) ^ 2) := by ring

/-- Pointwise BDF2 identity
$(3a - 4b + c) a = \frac{1}{2}(a^2 + (2a - b)^2 - b^2 - (2b - c)^2 + (a - 2b + c)^2)$. -/
theorem scalar_bdf2_mul_self (a b c : ℝ) :
    (3 * a - 4 * b + c) * a =
      (1 / 2 : ℝ) * (a ^ 2 + (2 * a - b) ^ 2 - b ^ 2 - (2 * b - c) ^ 2 + (a - 2 * b + c) ^ 2) := by
  ring

/-- Hilbert-space backward-Euler inner-product identity
$\langle a - b, a \rangle = \frac{1}{2}(\|a\|^2 - \|b\|^2 + \|a - b\|^2)$. -/
theorem inner_sub_self_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) :
    ⟪a - b, a⟫ = (1 / 2 : ℝ) * (‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2) := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

/-- Hilbert-space BDF2 inner-product identity (equation `\eqref{ep1}`), derived from
`LinearMultistep.bdf2_g_identity`. -/
theorem inner_bdf2_self_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) :
    ⟪(3 : ℝ) • a - (4 : ℝ) • b + c, a⟫ =
      (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖(2 : ℝ) • a - b‖ ^ 2 - ‖b‖ ^ 2 - ‖(2 : ℝ) • b - c‖ ^ 2 +
        ‖a - (2 : ℝ) • b + c‖ ^ 2) := by
  have h := LinearMultistep.bdf2_g_identity a b c
  have hlin : (3 : ℝ) • a - (4 : ℝ) • b + c =
      (2 : ℝ) • ((3 / 2 : ℝ) • a - (2 : ℝ) • b + (1 / 2 : ℝ) • c) := by
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
  rw [hlin, inner_smul_left, RCLike.conj_to_real, h]
  simp only [LinearMultistep.bdf2GNorm_def]
  ring

private lemma integral_three_terms {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ : α → ℝ}
    (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ) (h₃ : IntegrableOn f₃ s μ) :
    ∫ x in s, (f₁ x - f₂ x + f₃ x) ∂μ =
      (∫ x in s, f₁ x ∂μ) - (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) := by
  have h12 : IntegrableOn (fun x ↦ f₁ x - f₂ x) s μ := h₁.sub h₂
  exact (integral_add h12 h₃).trans (congrArg (· + ∫ x in s, f₃ x ∂μ) (integral_sub h₁ h₂))

/-- $L^2(\Omega)$ scalar backward-Euler identity (`\eqref{a-ba}`). -/
theorem l2InnerScalar_sub_self {f g : SpaceVec d → ℝ}
    (hf : IntegrableOn (fun x ↦ (f x) ^ 2) Ω)
    (hg : IntegrableOn (fun x ↦ (g x) ^ 2) Ω)
    (hfg : IntegrableOn (fun x ↦ (f x - g x) ^ 2) Ω) :
    l2InnerScalar Ω (fun x ↦ f x - g x) f =
      (1 / 2 : ℝ) * (l2NormSqScalar Ω f - l2NormSqScalar Ω g +
        l2NormSqScalar Ω (fun x ↦ f x - g x)) := by
  simp only [l2InnerScalar_def, l2NormSqScalar_def, scalar_sub_mul_self, integral_const_mul]
  congr 1
  exact integral_three_terms hf hg hfg

/-- $L^2(\Omega)$ vector backward-Euler identity (`\eqref{a-ba}`). -/
theorem l2InnerVec_sub_self {u v : SpaceVec d → SpaceVec d}
    (hu : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω)
    (hv : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) Ω)
    (huv : IntegrableOn (fun x ↦ ‖u x - v x‖ ^ 2) Ω) :
    l2InnerVec Ω (fun x ↦ u x - v x) u =
      (1 / 2 : ℝ) * (l2NormSqVec Ω u - l2NormSqVec Ω v + l2NormSqVec Ω (fun x ↦ u x - v x)) := by
  simp only [l2InnerVec_def, l2NormSqVec_def, inner_sub_self_real, integral_const_mul]
  congr 1
  exact integral_three_terms hu hv huv

private lemma integral_five_terms {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ}
    (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ) (h₃ : IntegrableOn f₃ s μ)
    (h₄ : IntegrableOn f₄ s μ) (h₅ : IntegrableOn f₅ s μ) :
    ∫ x in s, (f₁ x + f₂ x - f₃ x - f₄ x + f₅ x) ∂μ =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) - (∫ x in s, f₃ x ∂μ) -
        (∫ x in s, f₄ x ∂μ) + (∫ x in s, f₅ x ∂μ) := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) s μ := h₁.add h₂
  have h123 : IntegrableOn (fun x ↦ f₁ x + f₂ x - f₃ x) s μ := h12.sub h₃
  have h1234 : IntegrableOn (fun x ↦ f₁ x + f₂ x - f₃ x - f₄ x) s μ := h123.sub h₄
  rw [integral_add h1234 h₅, integral_sub h123 h₄, integral_sub h12 h₃, integral_add h₁ h₂]

/-- $L^2(\Omega)$ scalar BDF2 identity (`\eqref{ep1}`). -/
theorem l2InnerScalar_bdf2_self {a b c : SpaceVec d → ℝ}
    (ha : IntegrableOn (fun x ↦ (a x) ^ 2) Ω)
    (hab : IntegrableOn (fun x ↦ (2 * a x - b x) ^ 2) Ω)
    (hb : IntegrableOn (fun x ↦ (b x) ^ 2) Ω)
    (hbc : IntegrableOn (fun x ↦ (2 * b x - c x) ^ 2) Ω)
    (habc : IntegrableOn (fun x ↦ (a x - 2 * b x + c x) ^ 2) Ω) :
    l2InnerScalar Ω (fun x ↦ 3 * a x - 4 * b x + c x) a =
      (1 / 2 : ℝ) * (l2NormSqScalar Ω a + l2NormSqScalar Ω (fun x ↦ 2 * a x - b x) -
        l2NormSqScalar Ω b - l2NormSqScalar Ω (fun x ↦ 2 * b x - c x) +
        l2NormSqScalar Ω (fun x ↦ a x - 2 * b x + c x)) := by
  simp only [l2InnerScalar_def, l2NormSqScalar_def, scalar_bdf2_mul_self]
  rw [integral_const_mul, integral_five_terms ha hab hb hbc habc]

/-- $L^2(\Omega)$ vector BDF2 identity (`\eqref{ep1}`). -/
theorem l2InnerVec_bdf2_self {a b c : SpaceVec d → SpaceVec d}
    (ha : IntegrableOn (fun x ↦ ‖a x‖ ^ 2) Ω)
    (hab : IntegrableOn (fun x ↦ ‖(2 : ℝ) • a x - b x‖ ^ 2) Ω)
    (hb : IntegrableOn (fun x ↦ ‖b x‖ ^ 2) Ω)
    (hbc : IntegrableOn (fun x ↦ ‖(2 : ℝ) • b x - c x‖ ^ 2) Ω)
    (habc : IntegrableOn (fun x ↦ ‖a x - (2 : ℝ) • b x + c x‖ ^ 2) Ω) :
    l2InnerVec Ω (fun x ↦ (3 : ℝ) • a x - (4 : ℝ) • b x + c x) a =
      (1 / 2 : ℝ) * (l2NormSqVec Ω a + l2NormSqVec Ω (fun x ↦ (2 : ℝ) • a x - b x) -
        l2NormSqVec Ω b - l2NormSqVec Ω (fun x ↦ (2 : ℝ) • b x - c x) +
        l2NormSqVec Ω (fun x ↦ a x - (2 : ℝ) • b x + c x)) := by
  simp only [l2InnerVec_def, l2NormSqVec_def, inner_bdf2_self_real]
  rw [integral_const_mul, integral_five_terms ha hab hb hbc habc]

/-- $L^2(\Omega)$ matrix BDF2 identity (`\eqref{ep1}`). -/
theorem l2InnerMat_bdf2_self {A B C : SpaceVec d → SpaceMat d}
    (hA : IntegrableOn (fun x ↦ ∑ i, ∑ j, (A x i j) ^ 2) Ω)
    (hAB : IntegrableOn (fun x ↦ ∑ i, ∑ j, (2 * A x i j - B x i j) ^ 2) Ω)
    (hB : IntegrableOn (fun x ↦ ∑ i, ∑ j, (B x i j) ^ 2) Ω)
    (hBC : IntegrableOn (fun x ↦ ∑ i, ∑ j, (2 * B x i j - C x i j) ^ 2) Ω)
    (hABC : IntegrableOn (fun x ↦ ∑ i, ∑ j, (A x i j - 2 * B x i j + C x i j) ^ 2) Ω) :
    l2InnerMat Ω (fun x i j ↦ 3 * A x i j - 4 * B x i j + C x i j) A =
      (1 / 2 : ℝ) * (l2NormSqMat Ω A + l2NormSqMat Ω (fun x i j ↦ 2 * A x i j - B x i j) -
        l2NormSqMat Ω B - l2NormSqMat Ω (fun x i j ↦ 2 * B x i j - C x i j) +
        l2NormSqMat Ω (fun x i j ↦ A x i j - 2 * B x i j + C x i j)) := by
  have hpt : ∀ x,
      (∑ i : Fin d, ∑ j : Fin d, (3 * A x i j - 4 * B x i j + C x i j) * A x i j) =
      (1 / 2 : ℝ) * ((∑ i, ∑ j, (A x i j) ^ 2) +
        (∑ i, ∑ j, (2 * A x i j - B x i j) ^ 2) -
        (∑ i, ∑ j, (B x i j) ^ 2) -
        (∑ i, ∑ j, (2 * B x i j - C x i j) ^ 2) +
        (∑ i, ∑ j, (A x i j - 2 * B x i j + C x i j) ^ 2)) := by
    intro x
    simp only [scalar_bdf2_mul_self, ← Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  simp only [l2InnerMat_def, l2NormSqMat_def, hpt]
  rw [integral_const_mul, integral_five_terms hA hAB hB hBC hABC]

end L2InnerAndNorm

section DifferentialOperators

variable {d : ℕ}

/-- Scalar gradient $(\nabla p)(x) \in \mathbb{R}^d$ with components $\partial_j p(x)$. -/
def gradScalar (p : SpaceVec d → ℝ) (x : SpaceVec d) : SpaceVec d :=
  WithLp.toLp 2 fun j : Fin d ↦ fderiv ℝ p x (basisVec d j)

lemma gradScalar_apply (p : SpaceVec d → ℝ) (x : SpaceVec d) (j : Fin d) :
    gradScalar p x j = fderiv ℝ p x (basisVec d j) := rfl

/-- `gradScalar` agrees with Mathlib's `gradient` on $\mathbb{R}^d$. -/
theorem gradScalar_eq_gradient (p : SpaceVec d → ℝ) (x : SpaceVec d) :
    gradScalar p x = ∇ p x := by
  ext j
  rw [gradScalar_apply, show (∇ p x) j = ⟪∇ p x, basisVec d j⟫ by
    rw [PiLp.inner_apply]; simp [basisVec], inner_gradient_left]

/-- Vector gradient (Jacobian) $(\nabla u)_{ij}(x) = \partial_j u_i(x)$. -/
def gradVec (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceMat d :=
  fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (basisVec d j)

lemma gradVec_apply (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) (i j : Fin d) :
    gradVec u x i j = fderiv ℝ (fun y ↦ u y i) x (basisVec d j) := rfl

/-- Coordinate divergence $(\nabla \cdot u)(x) = \sum_{j=0}^{d-1} \partial_j u_j(x)$. -/
def divVec (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) : ℝ :=
  ∑ j : Fin d, gradVec u x j j

lemma divVec_def (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    divVec u x = ∑ j : Fin d, gradVec u x j j := rfl

theorem divVec_eq_fderivDivergence (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    divVec u x = fderivDivergence u x := by
  rw [MeasureTheory.fderivDivergence_def]
  rfl

/-- Scalar Laplacian $(\Delta p)(x) = \sum_{j=0}^{d-1} \partial_j(\partial_j p)(x)$. -/
def laplacianScalar (p : SpaceVec d → ℝ) (x : SpaceVec d) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ p y (basisVec d j)) x (basisVec d j)

lemma laplacianScalar_def (p : SpaceVec d → ℝ) (x : SpaceVec d) :
    laplacianScalar p x =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ p y (basisVec d j)) x (basisVec d j) := rfl

/-- `laplacianScalar` agrees with Mathlib's `Δ p x` whenever `fderiv ℝ p` is differentiable at
`x`. -/
theorem laplacianScalar_eq_laplacian {p : SpaceVec d → ℝ} {x : SpaceVec d}
    (hp : DifferentiableAt ℝ (fderiv ℝ p) x) :
    laplacianScalar p x = Δ p x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ j : Fin d, basisVec d j = b j := fun j ↦ by simp [basisVec, b]
  have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (x := x) hp
  simpa [laplacianScalar, hb] using hsum.symm

/-- Vector Laplacian $(\Delta u)_i(x) = \Delta (u_i)(x)$. -/
def laplacianVec (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceVec d :=
  WithLp.toLp 2 fun i : Fin d ↦ laplacianScalar (fun y ↦ u y i) x

lemma laplacianVec_apply (u : SpaceVec d → SpaceVec d) (x : SpaceVec d) (i : Fin d) :
    laplacianVec u x i = laplacianScalar (fun y ↦ u y i) x := rfl

/-- `laplacianVec` agrees with Mathlib's `Δ u x` whenever `u` is $C^2$ at `x`. -/
theorem laplacianVec_eq_laplacian {u : SpaceVec d → SpaceVec d} {x : SpaceVec d}
    (hu : ContDiffAt ℝ 2 u x) :
    laplacianVec u x = Δ u x := by
  ext i
  let pi : SpaceVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hclm := hu.laplacian_CLM_comp_left (l := pi)
  have hcomp : (⇑pi ∘ u) = fun y ↦ u y i := rfl
  have hpi_cd : ContDiffAt ℝ 2 (fun y ↦ u y i) x := pi.contDiff.contDiffAt.comp x hu
  have hpi_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y i)) x :=
    (hpi_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [laplacianVec_apply, laplacianScalar_eq_laplacian hpi_diff, ← hcomp, hclm]
  rfl

/-- Matrix divergence $(\nabla \cdot M)_j(x) = \sum_{k=0}^{d-1} \partial_k M_{jk}(x)$. -/
def divMat (M : SpaceVec d → SpaceMat d) (x : SpaceVec d) : SpaceVec d :=
  WithLp.toLp 2 fun j : Fin d ↦ ∑ k : Fin d, fderiv ℝ (fun y ↦ M y j k) x (basisVec d k)

lemma divMat_def (M : SpaceVec d → SpaceMat d) (x : SpaceVec d) (j : Fin d) :
    divMat M x j = ∑ k : Fin d, fderiv ℝ (fun y ↦ M y j k) x (basisVec d k) := rfl

/-- Nonlinear convection term
$((u \cdot \nabla) d)_i(x) = \sum_{j=0}^{d-1} u_j(x) \partial_j d_i(x)$. -/
def convectVec (u dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceVec d :=
  WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, u x j * gradVec dField x i j

lemma convectVec_apply (u dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) (i : Fin d) :
    convectVec u dField x i = ∑ j : Fin d, u x j * gradVec dField x i j := rfl

/-- Elastic transpose product
$((\nabla d)^t w)_j(x) = \sum_{i=0}^{d-1} (\partial_j d_i(x)) w_i(x)$. -/
def gradVecTransposeMul (dField w : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceVec d :=
  WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d, gradVec dField x i j * w x i

lemma gradVecTransposeMul_apply (dField w : SpaceVec d → SpaceVec d) (x : SpaceVec d) (j : Fin d) :
    gradVecTransposeMul dField w x j = ∑ i : Fin d, gradVec dField x i j * w x i := rfl

/-- Ericksen elastic stress tensor $((\nabla d)^t \nabla d)_{jk}(x) =
\sum_{i=0}^{d-1} (\partial_j d_i(x))(\partial_k d_i(x))$. -/
def ericksenStress (dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceMat d :=
  fun j k ↦ ∑ i : Fin d, gradVec dField x i j * gradVec dField x i k

lemma ericksenStress_def (dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) (j k : Fin d) :
    ericksenStress dField x j k = ∑ i : Fin d, gradVec dField x i j * gradVec dField x i k := rfl

/-- Pointwise Frobenius squared norm $|\nabla d(x)|^2 = \sum_{i,j} (\partial_j d_i(x))^2$. -/
def gradVecFrobNormSq (dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (gradVec dField x i j) ^ 2

lemma gradVecFrobNormSq_def (dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    gradVecFrobNormSq dField x = ∑ i : Fin d, ∑ j : Fin d, (gradVec dField x i j) ^ 2 := rfl

/-- Dimension-unified $L^2(\Omega)$ squared curl norm
$\|\nabla \times v\|_{L^2(\Omega)}^2 =
\int_\Omega \frac{1}{2}\sum_{i,j} (\partial_i v_j - \partial_j v_i)^2\,dx$,
agreeing identically with $\int_\Omega (\partial_0 v_1 - \partial_1 v_0)^2\,dx$ in $2\mathrm{D}$
and $\int_\Omega \|\mathrm{curl}\,v\|^2\,dx$ in $3\mathrm{D}$. -/
def curlNormSq (Ω : Set (SpaceVec d)) (v : SpaceVec d → SpaceVec d) : ℝ :=
  ∫ x in Ω, (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2

lemma curlNormSq_def (Ω : Set (SpaceVec d)) (v : SpaceVec d → SpaceVec d) :
    curlNormSq Ω v =
      ∫ x in Ω, (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (gradVec v x j i - gradVec v x i j) ^ 2 := rfl

theorem curlNormSq_nonneg (Ω : Set (SpaceVec d)) (v : SpaceVec d → SpaceVec d) :
    0 ≤ curlNormSq Ω v :=
  integral_nonneg fun _ ↦ mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- In $2\mathrm{D}$, `curlNormSq` equals $\int_\Omega (\partial_0 v_1 - \partial_1 v_0)^2\,dx$. -/
theorem curlNormSq_two_eq (Ω : Set (SpaceVec 2)) (v : SpaceVec 2 → SpaceVec 2) :
    curlNormSq Ω v = ∫ x in Ω, (gradVec v x 1 0 - gradVec v x 0 1) ^ 2 := by
  simp only [curlNormSq, Fin.sum_univ_two]
  congr 1 with x
  ring

/-- In $3\mathrm{D}$, `curlNormSq` equals `l2NormSqVec Ω (IncompressibleNavierStokes.vecCurl v)`. -/
theorem curlNormSq_three_eq (Ω : Set (SpaceVec 3)) (v : SpaceVec 3 → SpaceVec 3) :
    curlNormSq Ω v = l2NormSqVec Ω (IncompressibleNavierStokes.vecCurl v) := by
  simp only [curlNormSq, l2NormSqVec_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three, IncompressibleNavierStokes.vecCurl_apply,
    IncompressibleNavierStokes.curlIndexPair_zero, IncompressibleNavierStokes.curlIndexPair_one,
    IncompressibleNavierStokes.curlIndexPair_two, gradVec_apply, basisVec]
  congr 1 with x
  ring

/-- Pointwise inner-product adjointness $(u \cdot \nabla d) \cdot w = u \cdot ((\nabla d)^t w)$. -/
theorem inner_convectVec_eq_inner_gradVecTransposeMul
    (u dField w : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    ⟪convectVec u dField x, w x⟫ = ⟪u x, gradVecTransposeMul dField w x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, convectVec_apply,
    gradVecTransposeMul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- $L^2(\Omega)$ adjointness $(u \cdot \nabla d, w)_{L^2(\Omega)} =
((\nabla d)^t w, u)_{L^2(\Omega)}$ used in `\eqref{eq:sav-5}`. -/
theorem l2InnerVec_convectVec_eq (Ω : Set (SpaceVec d))
    (u dField w : SpaceVec d → SpaceVec d) :
    l2InnerVec Ω (convectVec u dField) w = l2InnerVec Ω (gradVecTransposeMul dField w) u := by
  simp only [l2InnerVec_def]
  congr 1 with x
  rw [inner_convectVec_eq_inner_gradVecTransposeMul, real_inner_comm]

/-- Gradient of the Ginzburg–Landau potential
$\nabla F_\varepsilon(d) = (\nabla d)^t f_\varepsilon(d)$ where
$F_\varepsilon(d) = \frac{1}{4\varepsilon^2}(\|d\|^2 - 1)^2$ and
$f_\varepsilon(d) = \frac{1}{\varepsilon^2}(\|d\|^2 - 1) d$. -/
theorem gradScalar_ginzburgLandauPotential (ε : ℝ) {dField : SpaceVec d → SpaceVec d}
    (hd : ContDiff ℝ 1 dField) (x : SpaceVec d) :
    gradScalar (fun y ↦ (1 / (4 * ε ^ 2)) * (‖dField y‖ ^ 2 - 1) ^ 2) x =
      gradVecTransposeMul dField
        (fun y ↦ ((1 / ε ^ 2) * (‖dField y‖ ^ 2 - 1)) • dField y) x := by
  ext j
  rw [gradScalar_apply, gradVecTransposeMul_apply]
  have hd_i : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ dField y i) x :=
    fun i ↦ ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hd).differentiable
      one_ne_zero x
  have hnorm_eq : ∀ y, ‖dField y‖ ^ 2 - 1 = (∑ i : Fin d, (dField y i) ^ 2) - 1 := fun y ↦ by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  have hsum_has : HasFDerivAt (fun y ↦ ∑ i : Fin d, (dField y i) ^ 2)
      (∑ i : Fin d, (2 * dField x i) • fderiv ℝ (fun y ↦ dField y i) x) x := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasFDerivAt (fun y ↦ (dField y i) ^ 2)
          ((2 * dField x i) • fderiv ℝ (fun y ↦ dField y i) x) x := by
      intro i _
      have hp := (hd_i i).hasFDerivAt.pow 2
      have h2 : (2 : ℝ) * (dField x i) ^ (2 - 1) = 2 * dField x i := by ring
      simpa [h2] using hp
    exact HasFDerivAt.fun_sum hterm
  have hdiff_has : HasFDerivAt (fun y ↦ (∑ i : Fin d, (dField y i) ^ 2) - 1)
      (∑ i : Fin d, (2 * dField x i) • fderiv ℝ (fun y ↦ dField y i) x) x :=
    hsum_has.sub_const 1
  have hpot_has := (hdiff_has.pow 2).const_mul (1 / (4 * ε ^ 2))
  simp_rw [hnorm_eq]
  rw [hpot_has.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    PiLp.smul_apply, Finset.mul_sum, gradVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Elastic tensor decomposition (`\eqref{elastic_tensor}`):
$\nabla \cdot ((\nabla d)^t \nabla d) = \nabla(\frac{1}{2}|\nabla d|^2) - (\nabla d)^t (-\Delta d)$
for any $C^2$ vector field $d : \mathbb{R}^d \to \mathbb{R}^d$. -/
theorem divMat_ericksenStress {dField : SpaceVec d → SpaceVec d}
    (hd : ContDiff ℝ 2 dField) (x : SpaceVec d) :
    divMat (ericksenStress dField) x =
      gradScalar (fun y ↦ (1 / 2 : ℝ) * gradVecFrobNormSq dField y) x -
        gradVecTransposeMul dField (fun y ↦ -laplacianVec dField y) x := by
  have hdi : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ dField y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hd
  have hgrad_diff : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ gradVec dField y i j) := by
    intro i j
    have h1 := ((hdi i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := basisVec d j))
    exact h1.differentiable one_ne_zero
  have hsymm : ∀ i j k : Fin d,
      fderiv ℝ (fun y ↦ gradVec dField y i k) x (basisVec d j) =
        fderiv ℝ (fun y ↦ gradVec dField y i j) x (basisVec d k) := by
    intro i j k
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ dField y i)) x :=
      ((hdi i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hs := ((hdi i).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
      (basisVec d j) (basisVec d k)
    simp only [gradVec_apply]
    rw [fderiv_clm_apply hf' (differentiableAt_const _),
      fderiv_clm_apply hf' (differentiableAt_const _)]
    simpa using hs
  ext j
  simp only [divMat, PiLp.sub_apply, gradScalar_apply, gradVecTransposeMul_apply,
    gradVecFrobNormSq, ericksenStress]
  have hfrob_has : HasFDerivAt
      (fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ k : Fin d, (gradVec dField y i k) ^ 2)
      ((1 / 2 : ℝ) • ∑ i : Fin d, ∑ k : Fin d,
        (2 * gradVec dField x i k) • fderiv ℝ (fun y ↦ gradVec dField y i k) x) x := by
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin d, ∑ k : Fin d, (gradVec dField y i k) ^ 2)
        (∑ i : Fin d, ∑ k : Fin d,
          (2 * gradVec dField x i k) • fderiv ℝ (fun y ↦ gradVec dField y i k) x) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hp := (hgrad_diff i k x).hasFDerivAt.pow 2
      have h2 : (2 : ℝ) * (gradVec dField x i k) ^ (2 - 1) = 2 * gradVec dField x i k := by ring
      simpa [h2] using hp
    exact hsum.const_mul (1 / 2 : ℝ)
  rw [hfrob_has.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    PiLp.neg_apply, laplacianVec_apply, laplacianScalar]
  have h1 : (∑ k : Fin d, fderiv ℝ (fun y ↦ ∑ i : Fin d, gradVec dField y i j *
        gradVec dField y i k) x (basisVec d k)) =
      ∑ i : Fin d, ∑ k : Fin d,
        (fderiv ℝ (fun y ↦ gradVec dField y i j) x (basisVec d k) * gradVec dField x i k +
          gradVec dField x i j * fderiv ℝ (fun y ↦ gradVec dField y i k) x (basisVec d k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin d, gradVec dField y i j * gradVec dField y i k)
        (∑ i : Fin d, (gradVec dField x i j • fderiv ℝ (fun y ↦ gradVec dField y i k) x +
          gradVec dField x i k • fderiv ℝ (fun y ↦ gradVec dField y i j) x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        (hgrad_diff i j x).hasFDerivAt.mul (hgrad_diff i k x).hasFDerivAt
    rw [hsum.fderiv]
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsymm i j k]
  simp only [gradVec_apply]
  ring

end DifferentialOperators

section GaussGreenIdentities

variable {d : ℕ} {Ω : Set (SpaceVec d)} {D : GaussGreenBundle d}

/-- Divergence theorem specialization on a `GaussGreenBundle` domain when the normal flux
vanishes identically on `frontier Ω`. -/
theorem integral_divVec_eq_zero_of_normal_zero (hGG : IsGaussGreenBoundaryDomain Ω D)
    {F : SpaceVec d → SpaceVec d} (hF : ContDiff ℝ 1 F)
    (hbnd : ∀ x ∈ frontier Ω, ⟪F x, D.outwardNormal x⟫ = 0) :
    ∫ x in Ω, divVec F x = 0 := by
  rw [MeasureTheory.isGaussGreenBoundaryDomain_iff] at hGG
  have h := (hGG.2.2.2.2.2.2.2 F hF).2.2
  simp_rw [divVec_eq_fderivDivergence]
  rw [h]
  exact setIntegral_eq_zero_of_forall_eq_zero hbnd

/-- Product rule for divergence:
$\nabla \cdot (p v) = \langle \nabla p, v \rangle + p (\nabla \cdot v)$. -/
theorem divVec_smul {p : SpaceVec d → ℝ} {v : SpaceVec d → SpaceVec d}
    (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 1 v) (x : SpaceVec d) :
    divVec (fun y ↦ p y • v y) x = ⟪gradScalar p x, v x⟫ + p x * divVec v x := by
  simp only [divVec, gradVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, gradScalar_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ v y j) x :=
    ((EuclideanSpace.proj j : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
  have hmul : HasFDerivAt (fun y ↦ p y * v y j)
      (p x • fderiv ℝ (fun y ↦ v y j) x + v x j • fderiv ℝ p x) x :=
    (hp.differentiable one_ne_zero x).hasFDerivAt.mul hvi.hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Integration by parts $(\nabla p, v)_{L^2(\Omega)} = -(p, \nabla \cdot v)_{L^2(\Omega)}$
whenever $p \langle v, n \rangle = 0$ on $\partial \Omega$. -/
theorem l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    {p : SpaceVec d → ℝ} {v : SpaceVec d → SpaceVec d}
    (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 1 v)
    (hint1 : IntegrableOn (fun x ↦ ⟪gradScalar p x, v x⟫) Ω)
    (hint2 : IntegrableOn (fun x ↦ p x * divVec v x) Ω)
    (hbnd : ∀ x ∈ frontier Ω, p x * ⟪v x, D.outwardNormal x⟫ = 0) :
    l2InnerVec Ω (gradScalar p) v = -l2InnerScalar Ω p (divVec v) := by
  have h0 := integral_divVec_eq_zero_of_normal_zero hGG (hp.smul hv) (fun x hx ↦ by
    change ⟪p x • v x, D.outwardNormal x⟫ = 0
    rw [inner_smul_left, RCLike.conj_to_real]
    exact hbnd x hx)
  have heq_smul : p • v = fun y ↦ p y • v y := rfl
  simp_rw [heq_smul, divVec_smul hp hv] at h0
  rw [integral_add hint1 hint2] at h0
  rw [l2InnerVec_def, l2InnerScalar_def]
  linarith

/-- Green's first identity
$(-\Delta \phi, \psi)_{L^2(\Omega)} = (\nabla \phi, \nabla \psi)_{L^2(\Omega)}$
whenever the boundary flux $\sum_i (\partial_n \phi_i) \psi_i$ vanishes on $\partial\Omega$. -/
theorem l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    {φ ψ : SpaceVec d → SpaceVec d}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ)
    (hint1 : IntegrableOn (fun x ↦ ⟪-laplacianVec φ x, ψ x⟫) Ω)
    (hint2 : IntegrableOn (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, gradVec φ x i j * gradVec ψ x i j) Ω)
    (hbnd : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec φ x i j * D.outwardNormal x j) * ψ x i = 0) :
    l2InnerVec Ω (fun x ↦ -laplacianVec φ x) ψ = l2InnerMat Ω (gradVec φ) (gradVec ψ) := by
  let F : SpaceVec d → SpaceVec d := fun x ↦
    WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d, gradVec φ x i j * ψ x i
  have hφ_i : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ φ y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hφ
  have hψ_i : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ ψ y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hψ
  have hgrad_cd : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ gradVec φ y i j) :=
    fun i j ↦ ((hφ_i i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := basisVec d j))
  have hF_cd : ContDiff ℝ 1 F :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦ (hgrad_cd i j).mul (hψ_i i))
  have h0 := integral_divVec_eq_zero_of_normal_zero hGG hF_cd (fun x hx ↦ by
    have hb := hbnd x hx
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    simp only [Finset.sum_mul] at hb
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans hb
    ring)
  have hdiv_pt : ∀ x, divVec F x =
      (∑ i : Fin d, ∑ j : Fin d, gradVec φ x i j * gradVec ψ x i j) -
        ⟪-laplacianVec φ x, ψ x⟫ := by
    intro x
    simp only [divVec, F]
    simp_rw [gradVec_apply (u := fun z ↦ WithLp.toLp 2 fun j ↦ ∑ i, gradVec φ z i j * ψ z i)]
    have hsum_j : ∀ j : Fin d,
        (fderiv ℝ (fun y ↦ ∑ i : Fin d, gradVec φ y i j * ψ y i) x) (basisVec d j) =
          ∑ i : Fin d, (gradVec φ x i j * gradVec ψ x i j +
            ψ x i * fderiv ℝ (fun y ↦ gradVec φ y i j) x (basisVec d j)) := by
      intro j
      have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin d, gradVec φ y i j * ψ y i)
          (∑ i : Fin d, (gradVec φ x i j • fderiv ℝ (fun y ↦ ψ y i) x +
            ψ x i • fderiv ℝ (fun y ↦ gradVec φ y i j) x)) x :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((hgrad_cd i j).differentiable one_ne_zero x).hasFDerivAt.mul
            ((hψ_i i).differentiable one_ne_zero x).hasFDerivAt
      rw [hsum.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, gradVec_apply]
    simp_rw [hsum_j]
    simp only [inner_neg_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, laplacianVec_apply, laplacianScalar, sub_neg_eq_add, ← Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [gradVec_apply]
  simp only [hdiv_pt] at h0
  rw [integral_sub hint2 hint1] at h0
  linarith [l2InnerVec_def Ω (fun x ↦ -laplacianVec φ x) ψ,
    l2InnerMat_def Ω (gradVec φ) (gradVec ψ)]

/-- Skew-symmetry of the stabilized convection term
$((u \cdot \nabla)v, v)_{L^2(\Omega)} + \frac{1}{2}((\nabla \cdot u)v, v)_{L^2(\Omega)} = 0$
when $v|_{\partial\Omega} = 0$. -/
theorem l2InnerVec_convectVec_skew
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    {u v : SpaceVec d → SpaceVec d}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hint1 : IntegrableOn (fun x ↦ ⟪convectVec u v x, v x⟫) Ω)
    (hint2 : IntegrableOn (fun x ↦ ⟪divVec u x • v x, v x⟫) Ω)
    (hbnd : ∀ x ∈ frontier Ω, v x = 0) :
    l2InnerVec Ω (convectVec u v) v +
      (1 / 2 : ℝ) * l2InnerVec Ω (fun x ↦ divVec u x • v x) v = 0 := by
  have hv_i : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ v y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv
  have hnorm_cd : ContDiff ℝ 1 (fun y ↦ ‖v y‖ ^ 2) := by
    have heq : (fun y ↦ ‖v y‖ ^ 2) = fun y ↦ ∑ i : Fin d, (v y i) ^ 2 := by
      ext y; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    rw [heq]
    exact ContDiff.sum fun i _ ↦ (hv_i i).pow 2
  have h0 := integral_divVec_eq_zero_of_normal_zero hGG (hnorm_cd.smul hu) (fun x hx ↦ by
    simp [hbnd x hx])
  have hdiv_pt : ∀ x, divVec (fun y ↦ (‖v y‖ ^ 2) • u y) x =
      2 * (⟪convectVec u v x, v x⟫ + (1 / 2 : ℝ) * ⟪divVec u x • v x, v x⟫) := by
    intro x
    rw [divVec_smul hnorm_cd hu x]
    have hgrad_norm : ⟪gradScalar (fun y ↦ ‖v y‖ ^ 2) x, u x⟫ =
        2 * ⟪convectVec u v x, v x⟫ := by
      have heq : (fun y ↦ ‖v y‖ ^ 2) = fun y ↦ ∑ i : Fin d, (v y i) ^ 2 := by
        ext y; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradScalar_apply,
        convectVec_apply, heq, Finset.mul_sum]
      have hp : ∀ k : Fin d, HasFDerivAt (fun y ↦ (v y k) ^ 2)
          ((2 * v x k) • fderiv ℝ (fun y ↦ v y k) x) x := fun k ↦ by
        simpa [nsmul_eq_mul] using
          ((hv_i k).differentiable one_ne_zero x).hasFDerivAt.pow 2
      have hsum : HasFDerivAt (fun y ↦ ∑ k : Fin d, (v y k) ^ 2)
          (∑ k : Fin d, (2 * v x k) • fderiv ℝ (fun y ↦ v y k) x) x :=
        HasFDerivAt.fun_sum fun k _ ↦ hp k
      have hterm : ∀ i : Fin d,
          u x i * (fderiv ℝ (fun y ↦ ∑ k : Fin d, (v y k) ^ 2) x) (basisVec d i) =
            ∑ k : Fin d, 2 * ((u x i * gradVec v x k i) * v x k) := by
        intro i
        rw [hsum.fderiv, sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [smul_apply, smul_eq_mul, gradVec_apply]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hgrad_norm, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have heq_smul : (fun y ↦ ‖v y‖ ^ 2) • u = fun y ↦ (‖v y‖ ^ 2) • u y := rfl
  simp_rw [heq_smul, hdiv_pt] at h0
  rw [integral_const_mul, integral_add hint1 (hint2.const_mul (1 / 2 : ℝ)),
    integral_const_mul] at h0
  linarith [l2InnerVec_def Ω (convectVec u v) v,
    l2InnerVec_def Ω (fun x ↦ divVec u x • v x) v]

/-- Vector-calculus identity
$\|\nabla \times v\|_{L^2(\Omega)}^2 + \|\nabla \cdot v\|_{L^2(\Omega)}^2 =
\|\nabla v\|_{L^2(\Omega)}^2$ for every $C^2$ vector field $v$ vanishing on $\partial\Omega$. -/
theorem curlNormSq_add_divVec_normSq_eq_gradVec_normSq
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    {v : SpaceVec d → SpaceVec d}
    (hv : ContDiff ℝ 2 v)
    (hint_curl : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2) Ω)
    (hint_div : IntegrableOn (fun x ↦ (divVec v x) ^ 2) Ω)
    (hint_grad : IntegrableOn (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (gradVec v x i j) ^ 2) Ω)
    (hbnd : ∀ x ∈ frontier Ω, v x = 0) :
    curlNormSq Ω v + l2NormSqScalar Ω (divVec v) = l2NormSqMat Ω (gradVec v) := by
  have hv_i : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ v y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv
  have hgrad_cd : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ gradVec v y i j) :=
    fun i j ↦ ((hv_i i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := basisVec d j))
  have hsymm : ∀ (x : SpaceVec d) (i j k : Fin d),
      fderiv ℝ (fun y ↦ gradVec v y i j) x (basisVec d k) =
        fderiv ℝ (fun y ↦ gradVec v y i k) x (basisVec d j) := by
    intro x i j k
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ v y i)) x :=
      ((hv_i i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hs := ((hv_i i).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
      (basisVec d k) (basisVec d j)
    simp only [gradVec_apply]
    rw [fderiv_clm_apply hf' (differentiableAt_const _),
      fderiv_clm_apply hf' (differentiableAt_const _)]
    simpa using hs
  let F : SpaceVec d → SpaceVec d := fun x ↦
    WithLp.toLp 2 fun k : Fin d ↦
      ∑ i : Fin d, (v x i * gradVec v x k i - v x k * gradVec v x i i)
  have hF_cd : ContDiff ℝ 1 F :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun k ↦ ContDiff.sum fun i _ ↦
        ((hv_i i).of_le one_le_two |>.mul (hgrad_cd k i)).sub
          ((hv_i k).of_le one_le_two |>.mul (hgrad_cd i i)))
  have h0 := integral_divVec_eq_zero_of_normal_zero hGG hF_cd (fun x hx ↦ by
    simp [F, PiLp.inner_apply, hbnd x hx])
  have hpt : ∀ x,
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2 +
        (divVec v x) ^ 2 - ∑ i : Fin d, ∑ j : Fin d, (gradVec v x i j) ^ 2 =
      -divVec F x := by
    intro x
    have hdivF : divVec F x =
        ∑ k : Fin d, ∑ i : Fin d,
          (gradVec v x i k * gradVec v x k i - gradVec v x k k * gradVec v x i i) := by
      simp only [divVec, F]
      have hterm_k : ∀ k : Fin d,
          gradVec (fun y ↦ WithLp.toLp 2 fun k' : Fin d ↦
              ∑ i : Fin d, (v y i * gradVec v y k' i - v y k' * gradVec v y i i)) x k k =
            ∑ i : Fin d,
              ((v x i * fderiv ℝ (fun y ↦ gradVec v y k i) x (basisVec d k) -
                  v x k * fderiv ℝ (fun y ↦ gradVec v y i i) x (basisVec d k)) +
                (gradVec v x i k * gradVec v x k i - gradVec v x k k * gradVec v x i i)) := by
        intro k
        rw [gradVec_apply]
        dsimp only
        have hsum : HasFDerivAt
            (fun y ↦ ∑ i : Fin d, (v y i * gradVec v y k i - v y k * gradVec v y i i))
            (∑ i : Fin d,
              ((v x i • fderiv ℝ (fun y ↦ gradVec v y k i) x +
                  gradVec v x k i • fderiv ℝ (fun y ↦ v y i) x) -
                (v x k • fderiv ℝ (fun y ↦ gradVec v y i i) x +
                  gradVec v x i i • fderiv ℝ (fun y ↦ v y k) x))) x :=
          HasFDerivAt.fun_sum fun i _ ↦
            (((hv_i i).differentiable (by norm_num) x).hasFDerivAt.mul
              ((hgrad_cd k i).differentiable one_ne_zero x).hasFDerivAt).sub
            (((hv_i k).differentiable (by norm_num) x).hasFDerivAt.mul
              ((hgrad_cd i i).differentiable one_ne_zero x).hasFDerivAt)
        rw [hsum.fderiv, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, gradVec_apply]
        ring
      simp_rw [hterm_k, Finset.sum_add_distrib]
      have hcancel : (∑ k : Fin d, ∑ i : Fin d,
          (v x i * fderiv ℝ (fun y ↦ gradVec v y k i) x (basisVec d k) -
            v x k * fderiv ℝ (fun y ↦ gradVec v y i i) x (basisVec d k))) = 0 := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun k i ↦
          v x i * fderiv ℝ (fun y ↦ gradVec v y k i) x (basisVec d k))]
        refine sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [hsymm x i k i]
      rw [hcancel, zero_add]
    rw [hdivF, divVec, sq, Finset.sum_mul_sum]
    have hswap : (∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i) ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, (gradVec v x i j) ^ 2 := Finset.sum_comm
    have hexp : ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, (gradVec v x i j) ^ 2) -
          ∑ i : Fin d, ∑ j : Fin d, gradVec v x i j * gradVec v x j i := by
      have hsub : ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := fun a b ↦ by ring
      have hcomm : (∑ i : Fin d, ∑ j : Fin d, gradVec v x j i * gradVec v x i j) =
          ∑ i : Fin d, ∑ j : Fin d, gradVec v x i j * gradVec v x j i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have h1 : (∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2) =
          (∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i) ^ 2) +
            (∑ i : Fin d, ∑ j : Fin d, (gradVec v x i j) ^ 2) -
            2 * ∑ i : Fin d, ∑ j : Fin d, gradVec v x i j * gradVec v x j i := by
        simp only [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcomm]
      rw [h1, hswap]
      ring
    have hcomm2 : (∑ k : Fin d, ∑ i : Fin d, gradVec v x i k * gradVec v x k i) =
        ∑ i : Fin d, ∑ j : Fin d, gradVec v x i j * gradVec v x j i := Finset.sum_comm
    rw [hexp]
    simp only [Finset.sum_sub_distrib]
    rw [hcomm2]
    ring
  have h12 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2 +
        (divVec v x) ^ 2) Ω := hint_curl.add hint_div
  have hint_eq : ∫ x in Ω,
      ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (gradVec v x j i - gradVec v x i j) ^ 2 +
        (divVec v x) ^ 2 - ∑ i : Fin d, ∑ j : Fin d, (gradVec v x i j) ^ 2) =
      ∫ x in Ω, -divVec F x :=
    integral_congr_ae (ae_of_all _ fun x ↦ hpt x)
  rw [integral_sub h12 hint_grad, integral_add hint_curl hint_div, integral_neg] at hint_eq
  rw [curlNormSq, l2NormSqScalar_def, l2NormSqMat_def]
  linarith

end GaussGreenIdentities

end Papers.arxiv_2503_19424
