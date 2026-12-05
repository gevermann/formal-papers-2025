module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhak Song, Beomhan Baek, Kwangjun Ahn,
   Chulhee Yun, "Through the River: Understanding the Benefit of Schedule-Free Methods for
   Language Model Training", arXiv:2507.09846 (v4), https://arxiv.org/abs/2507.09846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2507_09846.StabilityGD
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stability Threshold of Preconditioned Schedule-Free Gradient Descent

Spectral similarity of preconditioned sharpness, symmetric square-root iterate reparameterization
(Lemma D.1), weight-decay objective reduction, and the Edge-of-Stability divergence threshold of
preconditioned Schedule-Free Gradient Descent with weight decay (`SF-PrecondGDW`, Proposition 4.2)
from `arXiv:2507.09846v4`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.09846».inv_mul_eq_invSqrt_conj`,
  `Papers.«arxiv-2507.09846».spectrum_inv_mul_eq_spectrum_invSqrt_conj`,
  `Papers.«arxiv-2507.09846».preconditionedSharpness_eq_sharpness_invSqrt_conj`,
  `Papers.«arxiv-2507.09846».isGreatest_spectrum_preconditionedSharpness`,
  `Papers.«arxiv-2507.09846».sharpness_invSqrt_conj_add_smul`: spectral similarity and shift laws.
- `Papers.«arxiv-2507.09846».gradient_comp_invSqrt`,
  `Papers.«arxiv-2507.09846».sfPrecondGD_reparam`: Euclidean gradient chain rule and Lemma D.1
  (`\label{lemma:reparam}`).
- `Papers.«arxiv-2507.09846».precondRegularizedObjective`,
  `Papers.«arxiv-2507.09846».sfPrecondGDW_eq_sfPrecondGD`,
  `Papers.«arxiv-2507.09846».precondRegularizedObjective_quadraticObjective`,
  `Papers.«arxiv-2507.09846».precondRegularizedObjective_quadraticObjective_comp_invSqrt`:
  weight-decay reduction from `SF-PrecondGDW` to `SF-PrecondGD`.
- `Papers.«arxiv-2507.09846».stability_sfPrecondGDW`,
  `Papers.«arxiv-2507.09846».counterexample_stability_sfPrecondGDW_without_eigenmode_init`,
  `Papers.«arxiv-2507.09846».exists_intended_stability_sfPrecondGDW_witness`: Proposition 4.2
  (`\label{prop:stability_sfpgd}`), missing-eigenmode counterexample, and non-diagonal SPD witness.

## Source correspondence

- `main.tex` lines 369–378 (`\label{prop:stability_sfpgd}`) and
  `appendix.tex` lines 293–338 (`\label{lemma:reparam}`).
-/

public section

namespace Papers.arxiv_2507_09846

open Matrix Filter Topology
open scoped InnerProductSpace Gradient MatrixOrder

section PreconditionedTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← Matrix.toEuclideanCLM_apply, map_mul]; rfl

private theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [← Matrix.toEuclideanCLM_apply, map_one]; rfl

private theorem inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ ι) : ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  have hT_adj : (toEuclideanCLM (𝕜 := ℝ) M).adjoint = toEuclideanCLM (𝕜 := ℝ) M := by
    rw [Matrix.adjoint_toEuclideanCLM, (Matrix.isHermitian_iff_isSymm.mpr hM).eq]
  rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left, hT_adj,
    Matrix.toEuclideanCLM_apply]

private theorem invSqrt_mul_self_eq_sqrt {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    hP.invSqrt * P = CFC.sqrt P := by
  calc hP.invSqrt * P = hP.invSqrt * (CFC.sqrt P * CFC.sqrt P) := by
        rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    _ = (hP.invSqrt * CFC.sqrt P) * CFC.sqrt P := by rw [Matrix.mul_assoc]
    _ = CFC.sqrt P := by rw [hP.invSqrt_mul_sqrt, Matrix.one_mul]

private theorem norm_sqrt_toEuclideanLin_sq {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (w : EuclideanSpace ℝ ι) : ‖(CFC.sqrt P).toEuclideanLin w‖ ^ 2 = ⟪w, P.toEuclideanLin w⟫_ℝ := by
  have hS : (CFC.sqrt P).IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm hS,
    ← toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, real_inner_comm]

/-! ### Spectral Similarity of Preconditioned Sharpness -/

/-- Similarity factorization $\mathbf{P}^{-1}\mathbf{H} =
\mathbf{P}^{-1/2}(\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2})\mathbf{P}^{1/2}$ for SPD
$\mathbf{P}$. -/
theorem inv_mul_eq_invSqrt_conj {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix ι ι ℝ) :
    P⁻¹ * H = hP.invSqrt * (hP.invSqrt * H * hP.invSqrt) * CFC.sqrt P := by
  calc P⁻¹ * H = (hP.invSqrt * hP.invSqrt) * H * (hP.invSqrt * CFC.sqrt P) := by
        rw [hP.invSqrt_mul_invSqrt, hP.invSqrt_mul_sqrt, Matrix.mul_one]
    _ = hP.invSqrt * (hP.invSqrt * H * hP.invSqrt) * CFC.sqrt P := by simp only [Matrix.mul_assoc]

/-- The real spectrum of $\mathbf{P}^{-1}\mathbf{H}$ equals that of
$\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2}$. -/
theorem spectrum_inv_mul_eq_spectrum_invSqrt_conj {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix ι ι ℝ) : spectrum ℝ (P⁻¹ * H) = spectrum ℝ (hP.invSqrt * H * hP.invSqrt) := by
  have hu2 : IsUnit (CFC.sqrt P) :=
    Units.isUnit ⟨CFC.sqrt P, hP.invSqrt, hP.sqrt_mul_invSqrt, hP.invSqrt_mul_sqrt⟩
  ext μ; simp only [spectrum.mem_iff, not_iff_not]; rw [inv_mul_eq_invSqrt_conj hP H]
  have halg : algebraMap ℝ (Matrix ι ι ℝ) μ -
        hP.invSqrt * (hP.invSqrt * H * hP.invSqrt) * CFC.sqrt P =
      hP.invSqrt * (algebraMap ℝ (Matrix ι ι ℝ) μ - (hP.invSqrt * H * hP.invSqrt)) *
        CFC.sqrt P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hP.invSqrt_mul_sqrt]
  rw [halg, IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hP.isUnit_invSqrt, h⟩, hu2⟩⟩

/-- Preconditioned sharpness $\lambda_1(\mathbf{P}^{-1}\mathbf{H})$ equals the sharpness of
$\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2}$. -/
theorem preconditionedSharpness_eq_sharpness_invSqrt_conj {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix ι ι ℝ) : preconditionedSharpness P H = sharpness (hP.invSqrt * H * hP.invSqrt) := by
  rw [preconditionedSharpness_def, sharpness_def, spectrum_inv_mul_eq_spectrum_invSqrt_conj hP H]

/-- For SPD $\mathbf{P}$ and symmetric $\mathbf{H}$ on a nonempty finite index type,
`preconditionedSharpness P H` is the greatest element of `spectrum ℝ (P⁻¹ * H)`. -/
theorem isGreatest_spectrum_preconditionedSharpness [Nonempty ι] {P H : Matrix ι ι ℝ}
    (hP : P.PosDef) (hH : H.IsSymm) :
    IsGreatest (spectrum ℝ (P⁻¹ * H)) (preconditionedSharpness P H) := by
  rw [spectrum_inv_mul_eq_spectrum_invSqrt_conj hP H,
    preconditionedSharpness_eq_sharpness_invSqrt_conj hP H]
  exact isGreatest_spectrum_sharpness (hP.isSymm_invSqrt_mul_mul_invSqrt hH)

/-- Congruence by $\mathbf{P}^{-1/2}$ converts $\mathbf{H} + \lambda\mathbf{P}$ into
$\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2} + \lambda\mathbf{I}$. -/
theorem invSqrt_conj_add_smul {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix ι ι ℝ) (lam : ℝ) :
    hP.invSqrt * (H + lam • P) * hP.invSqrt =
      hP.invSqrt * H * hP.invSqrt + lam • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hP.invSqrt_mul_self_mul_invSqrt]

/-- Sharpness of $\mathbf{P}^{-1/2}(\mathbf{H} + \lambda\mathbf{P})\mathbf{P}^{-1/2}$ equals
$\lambda_1(\mathbf{P}^{-1}\mathbf{H}) + \lambda$. -/
theorem sharpness_invSqrt_conj_add_smul [Nonempty ι] {P H : Matrix ι ι ℝ} (hP : P.PosDef)
    (hH : H.IsSymm) (lam : ℝ) :
    sharpness (hP.invSqrt * (H + lam • P) * hP.invSqrt) = preconditionedSharpness P H + lam := by
  rw [invSqrt_conj_add_smul hP H lam,
    sharpness_add_smul_one (hP.isSymm_invSqrt_mul_mul_invSqrt hH) lam,
    ← preconditionedSharpness_eq_sharpness_invSqrt_conj hP H]

/-- Equivalence between right eigenvectors $\mathbf{q}$ of $\mathbf{P}^{-1}\mathbf{H}$ and
eigenvectors $\mathbf{P}^{1/2}\mathbf{q}$ of $\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2}$. -/
theorem inv_mul_toEuclideanLin_eq_smul_iff {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) (a : ℝ) :
    (P⁻¹ * H).toEuclideanLin q = a • q ↔
      (hP.invSqrt * H * hP.invSqrt).toEuclideanLin ((CFC.sqrt P).toEuclideanLin q) =
        a • (CFC.sqrt P).toEuclideanLin q := by
  constructor
  · intro hq
    have h1 := congr_arg (CFC.sqrt P).toEuclideanLin hq
    rw [map_smul, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← hP.invSqrt_mul_invSqrt,
      ← Matrix.mul_assoc (CFC.sqrt P), hP.sqrt_mul_invSqrt, Matrix.one_mul] at h1
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc, hP.invSqrt_mul_sqrt,
      Matrix.mul_one]
    exact h1
  · intro hq
    have h1 := congr_arg hP.invSqrt.toEuclideanLin hq
    rw [map_smul, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply, hP.invSqrt_mul_sqrt, toEuclideanLin_one_apply,
      ← inv_mul_eq_invSqrt_conj hP H] at h1
    exact h1

/-! ### Gradient Chain Rule and Reparameterization Lemma (Lemma D.1) -/

/-- Chain rule $\nabla_{\mathbf{w}} [f(\mathbf{P}^{-1/2}\mathbf{w})]
= \mathbf{P}^{-1/2} \nabla f(\mathbf{P}^{-1/2}\mathbf{w})$ for SPD $\mathbf{P}$. -/
theorem gradient_comp_invSqrt {P : Matrix ι ι ℝ} (hP : P.PosDef) (f : EuclideanSpace ℝ ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    ∇ (fun u ↦ f (hP.invSqrt.toEuclideanLin u)) w =
      hP.invSqrt.toEuclideanLin (∇ f (hP.invSqrt.toEuclideanLin w)) := by
  let S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) hP.invSqrt
  let R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
  have hS_apply : ∀ u, S u = hP.invSqrt.toEuclideanLin u := Matrix.toEuclideanCLM_apply _
  have hSR : ∀ u, S (R u) = u := fun u ↦ by
    rw [hS_apply, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply, hP.invSqrt_mul_sqrt,
      toEuclideanLin_one_apply]
  have hRS : R (S w) = w := by
    rw [Matrix.toEuclideanCLM_apply, hS_apply, ← toEuclideanLin_mul_apply, hP.sqrt_mul_invSqrt,
      toEuclideanLin_one_apply]
  by_cases hf : DifferentiableAt ℝ f (S w)
  · have hcomp : HasFDerivAt (fun u ↦ f (hP.invSqrt.toEuclideanLin u))
        ((fderiv ℝ f (S w)).comp S) w := by
      simpa only [Function.comp_def, hS_apply] using hf.hasFDerivAt.comp w S.hasFDerivAt
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left,
      hS_apply w, hS_apply v, inner_toEuclideanLin_symm hP.isSymm_invSqrt]
  · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ f (hP.invSqrt.toEuclideanLin u)) w := fun hd ↦ by
      have hd' : DifferentiableAt ℝ (fun u ↦ f (S u)) (R (S w)) := by
        rw [hRS]; simpa only [hS_apply] using hd
      exact hf (by simpa only [Function.comp_def, hSR] using hd'.comp (S w) R.differentiableAt)
    rw [gradient_eq_zero_of_not_differentiableAt hnot]
    rw [hS_apply] at hf
    rw [gradient_eq_zero_of_not_differentiableAt hf, map_zero]

/-- **Lemma D.1** (`\label{lemma:reparam}`): running `SF-GD` on
$\tilde{f}(\mathbf{w}) = f(\mathbf{P}^{-1/2}\mathbf{w})$ from
$\tilde{\mathbf{x}}_1 = \mathbf{P}^{1/2}\mathbf{x}_1$ yields
$(\tilde{\mathbf{x}}_t, \tilde{\mathbf{y}}_t, \tilde{\mathbf{z}}_t)
= (\mathbf{P}^{1/2}\mathbf{x}_t, \mathbf{P}^{1/2}\mathbf{y}_t, \mathbf{P}^{1/2}\mathbf{z}_t)$ of
`SF-PrecondGD` on $f$ for all $t$. -/
theorem sfPrecondGD_reparam {P : Matrix ι ι ℝ} (hP : P.PosDef) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    let fTilde : EuclideanSpace ℝ ι → ℝ := fun w ↦ f (hP.invSqrt.toEuclideanLin w)
    let x₁Tilde : EuclideanSpace ℝ ι := (CFC.sqrt P).toEuclideanLin x₁
    sfGDX fTilde β γ x₁Tilde t = (CFC.sqrt P).toEuclideanLin (sfPrecondGDX P f β γ x₁ t) ∧
      sfGDY fTilde β γ x₁Tilde t = (CFC.sqrt P).toEuclideanLin (sfPrecondGDY P f β γ x₁ t) ∧
      sfGDZ fTilde β γ x₁Tilde t = (CFC.sqrt P).toEuclideanLin (sfPrecondGDZ P f β γ x₁ t) := by
  dsimp only
  rw [sfGDX_def, sfGDY_def, sfGDZ_def, sfPrecondGDX_def, sfPrecondGDY_def, sfPrecondGDZ_def]
  have hintertwine : ∀ (s : ℕ) (y : EuclideanSpace ℝ ι),
      (CFC.sqrt P).toEuclideanLin (P⁻¹.toEuclideanLin (∇ f y)) =
        ∇ (fun w ↦ f (hP.invSqrt.toEuclideanLin w)) ((CFC.sqrt P).toEuclideanLin y) := fun _ y ↦ by
    rw [← toEuclideanLin_mul_apply, ← hP.invSqrt_mul_invSqrt, ← Matrix.mul_assoc,
      hP.sqrt_mul_invSqrt, Matrix.one_mul, gradient_comp_invSqrt hP, ← toEuclideanLin_mul_apply,
      hP.invSqrt_mul_sqrt, toEuclideanLin_one_apply]
  obtain ⟨hx, hy, hz⟩ := LinearMap.map_sfState (CFC.sqrt P).toEuclideanLin
    (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y))
    (fun _ w ↦ ∇ (fun u ↦ f (hP.invSqrt.toEuclideanLin u)) w) hintertwine β γ vanillaWeight x₁ t
  exact ⟨hx.symm, hy.symm, hz.symm⟩

/-! ### Weight-Decay Objective Reduction and Proposition 4.2 -/

/-- Weight-decay-regularized objective
$g(\mathbf{w}) = f(\mathbf{w}) + \frac{1}{2}\lambda \|\mathbf{P}^{1/2}\mathbf{w}\|^2$. -/
noncomputable def precondRegularizedObjective (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam : ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  f w + (1 / 2 : ℝ) * lam * ‖(CFC.sqrt P).toEuclideanLin w‖ ^ 2

theorem precondRegularizedObjective_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) (lam : ℝ) :
    precondRegularizedObjective P f lam =
      fun w ↦ f w + (1 / 2 : ℝ) * lam * ‖(CFC.sqrt P).toEuclideanLin w‖ ^ 2 := by rfl

@[simp]
theorem precondRegularizedObjective_apply (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam : ℝ) (w : EuclideanSpace ℝ ι) :
    precondRegularizedObjective P f lam w =
      f w + (1 / 2 : ℝ) * lam * ‖(CFC.sqrt P).toEuclideanLin w‖ ^ 2 := by rfl

/-- Preconditioned gradient identity
$\mathbf{P}^{-1}\nabla g(\mathbf{y}) = \mathbf{P}^{-1}\nabla f(\mathbf{y}) + \lambda\mathbf{y}$
(`appendix.tex` line 330). -/
theorem inv_toEuclideanLin_gradient_precondRegularizedObjective {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f y) (lam : ℝ) :
    P⁻¹.toEuclideanLin (∇ (precondRegularizedObjective P f lam) y) =
      P⁻¹.toEuclideanLin (∇ f y) + lam • y := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hfun : (fun u ↦ (1 / 2 : ℝ) * lam * ‖(CFC.sqrt P).toEuclideanLin u‖ ^ 2) =
      quadraticObjective (lam • P) 0 0 := by
    ext u; rw [quadraticObjective_apply, norm_sqrt_toEuclideanLin_sq hP u, map_smul,
      LinearMap.smul_apply, real_inner_smul_right, inner_zero_left]; ring
  have hreg : HasGradientAt (fun u ↦ (1 / 2 : ℝ) * lam * ‖(CFC.sqrt P).toEuclideanLin u‖ ^ 2)
      (lam • P.toEuclideanLin y) y := by
    rw [hfun]; simpa only [map_smul, LinearMap.smul_apply, add_zero] using
      hasGradientAt_quadraticObjective (hPsymm.smul lam) 0 0 y
  have hgrad : ∇ (precondRegularizedObjective P f lam) y = ∇ f y + lam • P.toEuclideanLin y := by
    change ∇ (f + fun u ↦ (1 / 2 : ℝ) * lam * ‖(CFC.sqrt P).toEuclideanLin u‖ ^ 2) y = _
    rw [TauCeti.gradient_add hf hreg.differentiableAt, hreg.gradient]
  rw [hgrad, map_add, map_smul, ← toEuclideanLin_mul_apply, ← hP.invSqrt_mul_invSqrt,
    Matrix.mul_assoc, invSqrt_mul_self_eq_sqrt hP, hP.invSqrt_mul_sqrt, toEuclideanLin_one_apply]

/-- For differentiable $f$ and SPD $\mathbf{P}$, `SF-PrecondGDW` on $f$ coincides identically at
all steps with `SF-PrecondGD` on `precondRegularizedObjective P f lam`. -/
theorem sfPrecondGDW_eq_sfPrecondGD {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (lam β γ : ℝ)
    (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDWX P f lam β γ x₁ t =
        sfPrecondGDX P (precondRegularizedObjective P f lam) β γ x₁ t ∧
      sfPrecondGDWY P f lam β γ x₁ t =
        sfPrecondGDY P (precondRegularizedObjective P f lam) β γ x₁ t ∧
      sfPrecondGDWZ P f lam β γ x₁ t =
        sfPrecondGDZ P (precondRegularizedObjective P f lam) β γ x₁ t := by
  have hstep : (fun (_ : ℕ) (y : EuclideanSpace ℝ ι) ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) =
      fun _ y ↦ P⁻¹.toEuclideanLin (∇ (precondRegularizedObjective P f lam) y) := by
    ext _ y i; rw [inv_toEuclideanLin_gradient_precondRegularizedObjective hP (hf y) lam]
  rw [sfPrecondGDWX_def, sfPrecondGDWY_def, sfPrecondGDWZ_def, sfPrecondGDX_def,
    sfPrecondGDY_def, sfPrecondGDZ_def, hstep]
  exact ⟨rfl, rfl, rfl⟩

/-- Adding $\frac{1}{2}\lambda\|\mathbf{P}^{1/2}\mathbf{w}\|^2$ to `quadraticObjective H g c₀`
yields `quadraticObjective (H + lam • P) g c₀`. -/
theorem precondRegularizedObjective_quadraticObjective {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ lam : ℝ) :
    precondRegularizedObjective P (quadraticObjective H g c₀) lam =
      quadraticObjective (H + lam • P) g c₀ := by
  ext w; rw [precondRegularizedObjective_apply, quadraticObjective_apply, quadraticObjective_apply,
    norm_sqrt_toEuclideanLin_sq hP w, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, real_inner_smul_right]; ring

/-- Reparameterizing `quadraticObjective H g c₀` by $\mathbf{P}^{-1/2}$ produces the quadratic
objective with matrix $\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2}$ and linear term
$\mathbf{P}^{-1/2}\mathbf{g}$. -/
theorem quadraticObjective_comp_invSqrt {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) (c₀ : ℝ) (w : EuclideanSpace ℝ ι) :
    quadraticObjective H g c₀ (hP.invSqrt.toEuclideanLin w) =
      quadraticObjective (hP.invSqrt * H * hP.invSqrt) (hP.invSqrt.toEuclideanLin g) c₀ w := by
  rw [quadraticObjective_apply, quadraticObjective_apply,
    ← inner_toEuclideanLin_symm hP.isSymm_invSqrt w, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, Matrix.mul_assoc, inner_toEuclideanLin_symm hP.isSymm_invSqrt g w]

/-- Under $\mathbf{w} \mapsto \mathbf{P}^{-1/2}\mathbf{w}$, the weight-decay-regularized quadratic
objective equals `quadraticObjective (hP.invSqrt * H * hP.invSqrt + lam • 1) (P^{-1/2} g) c₀`. -/
theorem precondRegularizedObjective_quadraticObjective_comp_invSqrt {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ lam : ℝ)
    (w : EuclideanSpace ℝ ι) :
    precondRegularizedObjective P (quadraticObjective H g c₀) lam
        (hP.invSqrt.toEuclideanLin w) =
      quadraticObjective (hP.invSqrt * H * hP.invSqrt + lam • (1 : Matrix ι ι ℝ))
        (hP.invSqrt.toEuclideanLin g) c₀ w := by
  rw [precondRegularizedObjective_quadraticObjective hP H g c₀ lam,
    quadraticObjective_comp_invSqrt hP (H + lam • P) g c₀ w, invSqrt_conj_add_smul hP H lam]

private theorem tendsto_norm_of_tendsto_norm_sqrt (P : Matrix ι ι ℝ) {u : ℕ → EuclideanSpace ℝ ι}
    (hu : Tendsto (fun t ↦ ‖(CFC.sqrt P).toEuclideanLin (u t)‖) atTop atTop) :
    Tendsto (fun t ↦ ‖u t‖) atTop atTop := by
  let C : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)‖ + 1
  have hC : 0 < C := by positivity
  refine tendsto_atTop_mono (fun t ↦ ?_) (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hC) hu)
  rw [inv_mul_le_iff₀ hC, ← Matrix.toEuclideanCLM_apply]
  exact (ContinuousLinearMap.le_opNorm _ (u t)).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg (u t)))

/-- **Proposition 4.2** (`\label{prop:stability_sfpgd}`): stability threshold of `SF-PrecondGDW` on
symmetric quadratic objectives. Whenever
$\lambda_1(\mathbf{P}^{-1}\mathbf{H}) > \frac{2}{(1 - \beta)\gamma} - \lambda$ and an associated top
eigenvector $\mathbf{q}$ of $\mathbf{P}^{-1}\mathbf{H}$ has nonzero inner product with
$\mathbf{H}\mathbf{x}_1 + \mathbf{g} + \lambda\mathbf{P}\mathbf{x}_1$, all three iterate sequences
$(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)$ diverge to $+\infty$ in Euclidean norm. -/
theorem stability_sfPrecondGDW [Nonempty ι] {P H : Matrix ι ι ℝ} (hP : P.PosDef) (hH : H.IsSymm)
    (g : EuclideanSpace ℝ ι) (c₀ lam : ℝ) {β γ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ : 0 < γ)
    {x₁ : EuclideanSpace ℝ ι}
    (hsharp : 2 / ((1 - β) * γ) - lam < preconditionedSharpness P H)
    (hinit : ∃ q : EuclideanSpace ℝ ι,
      (P⁻¹ * H).toEuclideanLin q = preconditionedSharpness P H • q ∧
        ⟪q, H.toEuclideanLin x₁ + g + lam • P.toEuclideanLin x₁⟫_ℝ ≠ 0) :
    Tendsto (fun t ↦ ‖sfPrecondGDWX P (quadraticObjective H g c₀) lam β γ x₁ t‖) atTop atTop ∧
      Tendsto (fun t ↦ ‖sfPrecondGDWY P (quadraticObjective H g c₀) lam β γ x₁ t‖) atTop atTop ∧
      Tendsto (fun t ↦ ‖sfPrecondGDWZ P (quadraticObjective H g c₀) lam β γ x₁ t‖) atTop atTop := by
  let Htil : Matrix ι ι ℝ := hP.invSqrt * H * hP.invSqrt + lam • (1 : Matrix ι ι ℝ)
  let gtil : EuclideanSpace ℝ ι := hP.invSqrt.toEuclideanLin g
  let x₁Til : EuclideanSpace ℝ ι := (CFC.sqrt P).toEuclideanLin x₁
  have hHtil : Htil.IsSymm :=
    (hP.isSymm_invSqrt_mul_mul_invSqrt hH).add (Matrix.isSymm_one.smul lam)
  have hsharp_eq : sharpness Htil = preconditionedSharpness P H + lam := by
    dsimp [Htil]; rw [← invSqrt_conj_add_smul hP H lam, sharpness_invSqrt_conj_add_smul hP hH lam]
  have hS : (CFC.sqrt P).IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  obtain ⟨q, hq_eig, hq_init⟩ := hinit
  have hinit_til : ∃ qTil : EuclideanSpace ℝ ι,
      Htil.toEuclideanLin qTil = sharpness Htil • qTil ∧
        ⟪qTil, ∇ (quadraticObjective Htil gtil c₀) x₁Til⟫_ℝ ≠ 0 := by
    refine ⟨(CFC.sqrt P).toEuclideanLin q, ?_, ?_⟩
    · have hq' :=
        (inv_mul_toEuclideanLin_eq_smul_iff hP H q (preconditionedSharpness P H)).mp hq_eig
      dsimp [Htil]; rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hq',
        toEuclideanLin_one_apply, ← add_smul, hsharp_eq]
    · have h1 : (hP.invSqrt * H * hP.invSqrt).toEuclideanLin x₁Til =
          hP.invSqrt.toEuclideanLin (H.toEuclideanLin x₁) := by
        dsimp [x₁Til]; rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc,
          hP.invSqrt_mul_sqrt, Matrix.mul_one, toEuclideanLin_mul_apply]
      have h2 : (lam • (1 : Matrix ι ι ℝ)).toEuclideanLin x₁Til =
          hP.invSqrt.toEuclideanLin (lam • P.toEuclideanLin x₁) := by
        dsimp [x₁Til]; rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
          ← invSqrt_mul_self_eq_sqrt hP, toEuclideanLin_mul_apply, ← map_smul]
      rw [gradient_quadraticObjective hHtil]; dsimp [Htil, gtil]
      rw [map_add, LinearMap.add_apply, h1, h2, ← map_add, ← map_add,
        ← inner_toEuclideanLin_symm hS, ← toEuclideanLin_mul_apply, hP.sqrt_mul_invSqrt,
        toEuclideanLin_one_apply, show H.toEuclideanLin x₁ + lam • P.toEuclideanLin x₁ + g =
          H.toEuclideanLin x₁ + g + lam • P.toEuclideanLin x₁ by abel]
      exact hq_init
  obtain ⟨hx, hy, hz⟩ := stability_sfgd hHtil gtil c₀ hβ₀ hβ₁ hγ (by linarith) hinit_til
  have hf_diff : Differentiable ℝ (quadraticObjective H g c₀) :=
    fun w ↦ (hasGradientAt_quadraticObjective hH g c₀ w).differentiableAt
  have hrel : ∀ t,
      sfGDX (quadraticObjective Htil gtil c₀) β γ x₁Til t =
          (CFC.sqrt P).toEuclideanLin (sfPrecondGDWX P (quadraticObjective H g c₀) lam β γ x₁ t) ∧
        sfGDY (quadraticObjective Htil gtil c₀) β γ x₁Til t =
          (CFC.sqrt P).toEuclideanLin (sfPrecondGDWY P (quadraticObjective H g c₀) lam β γ x₁ t) ∧
        sfGDZ (quadraticObjective Htil gtil c₀) β γ x₁Til t =
          (CFC.sqrt P).toEuclideanLin
            (sfPrecondGDWZ P (quadraticObjective H g c₀) lam β γ x₁ t) := fun t ↦ by
    obtain ⟨hwx, hwy, hwz⟩ := sfPrecondGDW_eq_sfPrecondGD hP hf_diff lam β γ x₁ t
    obtain ⟨hrx, hry, hrz⟩ :=
      sfPrecondGD_reparam hP (precondRegularizedObjective P (quadraticObjective H g c₀) lam) β γ x₁
        t
    rw [funext (precondRegularizedObjective_quadraticObjective_comp_invSqrt hP H g c₀ lam)]
      at hrx hry hrz
    exact ⟨hrx.trans (congr_arg _ hwx.symm), hry.trans (congr_arg _ hwy.symm),
      hrz.trans (congr_arg _ hwz.symm)⟩
  exact ⟨tendsto_norm_of_tendsto_norm_sqrt P (hx.congr fun t ↦ congr_arg norm (hrel t).1),
    tendsto_norm_of_tendsto_norm_sqrt P (hy.congr fun t ↦ congr_arg norm (hrel t).2.1),
    tendsto_norm_of_tendsto_norm_sqrt P (hz.congr fun t ↦ congr_arg norm (hrel t).2.2)⟩

end PreconditionedTheory

/-! ### Missing-Hypothesis Counterexample and Intended-Domain Witness -/

private theorem posDef_of_symm_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (hpos : ∀ v : Fin 2 → ℝ, (v 0 ≠ 0 ∨ v 1 ≠ 0) → 0 < star v ⬝ᵥ (A *ᵥ v)) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hA) fun v hv ↦ ?_
  refine hpos v ?_; by_contra! hall; exact hv (funext fun i ↦ by fin_cases i <;> simp [hall])

private theorem posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef :=
  posDef_of_symm_fin_two (Matrix.isSymm_diagonal _) fun v hv ↦ by
    have hexp : star v ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ v) = a * v 0 ^ 2 + b * v 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, diagonal_apply]; norm_num; ring
    rw [hexp]; rcases hv with h0 | h1 <;>
      nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Concrete $2 \times 2$ SPD quadratic instance showing that without nonzero projection of the
initial regularized gradient onto an unstable eigenspace of $\mathbf{P}^{-1}\mathbf{H}$,
`SF-PrecondGDW` can exceed the threshold with $\nabla f(\mathbf{x}_1) \neq 0$ while remaining
uniformly bounded in the closed unit ball. -/
theorem counterexample_stability_sfPrecondGDW_without_eigenmode_init :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![16, 1]
    let g : EuclideanSpace ℝ (Fin 2) := 0
    let c₀ : ℝ := 0
    let lam : ℝ := 1
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    P.PosDef ∧ H.PosDef ∧ H.IsSymm ∧ 0 < lam ∧ 0 ≤ β ∧ β < 1 ∧ 0 < γ ∧
      2 / ((1 - β) * γ) - lam < preconditionedSharpness P H ∧
      ∇ (quadraticObjective H g c₀) x₁ ≠ 0 ∧
      H.toEuclideanLin x₁ + g + lam • P.toEuclideanLin x₁ ≠ 0 ∧
      (∀ t, 1 ≤ t →
        ‖sfPrecondGDWX P (quadraticObjective H g c₀) lam β γ x₁ t‖ ≤ 1 ∧
          ‖sfPrecondGDWY P (quadraticObjective H g c₀) lam β γ x₁ t‖ ≤ 1 ∧
          ‖sfPrecondGDWZ P (quadraticObjective H g c₀) lam β γ x₁ t‖ ≤ 1) ∧
      ¬ Tendsto (fun t ↦ ‖sfPrecondGDWX P (quadraticObjective H g c₀) lam β γ x₁ t‖)
        atTop atTop := by
  intro P H g c₀ lam β γ x₁
  have hHSymm : H.IsSymm := Matrix.isSymm_diagonal _
  have hPPos : P.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hHPos : H.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hPinv : P⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1] := by
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hPinvH : P⁻¹ * H = Matrix.diagonal ![8, 1] := by
    rw [hPinv, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, H, Matrix.diagonal_apply]
  have hsharp : 2 / ((1 - β) * γ) - lam < preconditionedSharpness P H := by
    have h8mem : (8 : ℝ) ∈ spectrum ℝ (P⁻¹ * H) := by rw [hPinvH, spectrum_diagonal]; exact ⟨0, rfl⟩
    have h8le := (isGreatest_spectrum_preconditionedSharpness hPPos hHSymm).2 h8mem
    norm_num [β, γ, lam]; linarith
  have hHw1 : ∀ w : EuclideanSpace ℝ (Fin 2), (H.toEuclideanLin w) 1 = w 1 := fun w ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    simp [H]
  have hPw1 : ∀ w : EuclideanSpace ℝ (Fin 2), (P.toEuclideanLin w) 1 = w 1 := fun w ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    simp [P]
  have hgrad_ne : ∇ (quadraticObjective H g c₀) x₁ ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    rw [gradient_quadraticObjective hHSymm, PiLp.add_apply, hHw1] at h1; norm_num [x₁, g] at h1
  have hreg_ne : H.toEuclideanLin x₁ + g + lam • P.toEuclideanLin x₁ ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hHw1, hPw1, x₁, g, lam,
      PiLp.zero_apply] at h1; norm_num at h1
  let f := quadraticObjective H g c₀
  have hstep : ∀ y : EuclideanSpace ℝ (Fin 2),
      (P⁻¹.toEuclideanLin (∇ f y) + lam • y) 0 = 9 * y 0 ∧
        (P⁻¹.toEuclideanLin (∇ f y) + lam • y) 1 = 2 * y 1 := fun y ↦ by
    constructor <;>
    · rw [gradient_quadraticObjective hHSymm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        map_add, PiLp.add_apply, show g = 0 from rfl, map_zero, PiLp.zero_apply, add_zero,
        ← toEuclideanLin_mul_apply, hPinvH, ← Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp [lam]; ring
  have hcoord : ∀ {t : ℕ}, 1 ≤ t →
      sfPrecondGDWX P f lam β γ x₁ t 0 = 0 ∧ sfPrecondGDWZ P f lam β γ x₁ t 0 = 0 ∧
        |sfPrecondGDWX P f lam β γ x₁ t 1| ≤ 1 ∧ |sfPrecondGDWZ P f lam β γ x₁ t 1| ≤ 1 := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => simp [x₁]
    | succ k hk ih =>
      obtain ⟨hx0, hz0, hx1_le, hz1_le⟩ := ih
      have hy0 : sfPrecondGDWY P f lam β γ x₁ k 0 = 0 := by
        rw [sfPrecondGDWY_def, sfY_def, ← sfPrecondGDWX_def, ← sfPrecondGDWZ_def]; simp [hx0, hz0]
      have hz_next0 : sfPrecondGDWZ P f lam β γ x₁ (k + 1) 0 = 0 := by
        rw [sfPrecondGDWZ_def, sfZ_succ _ β γ vanillaWeight x₁ hk, ← sfPrecondGDWZ_def,
          ← sfPrecondGDWY_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, (hstep _).1, hy0, hz0]
        ring
      have hz_next1 : |sfPrecondGDWZ P f lam β γ x₁ (k + 1) 1| ≤ 1 := by
        have heq : sfPrecondGDWZ P f lam β γ x₁ (k + 1) 1 =
            (1 / 2 : ℝ) * sfPrecondGDWZ P f lam β γ x₁ k 1 -
              (1 / 2 : ℝ) * sfPrecondGDWX P f lam β γ x₁ k 1 := by
          rw [sfPrecondGDWZ_def, sfZ_succ _ β γ vanillaWeight x₁ hk, ← sfPrecondGDWZ_def,
            ← sfPrecondGDWY_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, (hstep _).2,
            sfPrecondGDWY_def, sfY_def, ← sfPrecondGDWX_def, ← sfPrecondGDWZ_def]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β, γ]; ring
        rw [heq]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; norm_num; linarith
      have hx_next0 : sfPrecondGDWX P f lam β γ x₁ (k + 1) 0 = 0 := by
        rw [sfPrecondGDWX_def, sfX_succ _ β γ vanillaWeight x₁ hk, ← sfPrecondGDWX_def,
          ← sfPrecondGDWZ_def]; simp [hx0, hz_next0]
      have hx_next1 : |sfPrecondGDWX P f lam β γ x₁ (k + 1) 1| ≤ 1 := by
        rw [sfPrecondGDWX_def, sfX_succ _ β γ vanillaWeight x₁ hk, ← sfPrecondGDWX_def,
          ← sfPrecondGDWZ_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (one_sub_vanillaWeight_nonneg (k + 1)),
          abs_of_nonneg (vanillaWeight_nonneg (k + 1))]
        nlinarith [one_sub_vanillaWeight_nonneg (k + 1), vanillaWeight_nonneg (k + 1)]
      exact ⟨hx_next0, hz_next0, hx_next1, hz_next1⟩
  have hnorm_le : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = 0 → |w 1| ≤ 1 → ‖w‖ ≤ 1 :=
      fun w hw0 hw1 ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hw0]; simp only [Real.norm_eq_abs, abs_zero,
      sq_abs]; exact (Real.sqrt_le_sqrt (by nlinarith [abs_le.mp hw1])).trans_eq Real.sqrt_one
  have hbdd : ∀ t, 1 ≤ t →
      ‖sfPrecondGDWX P f lam β γ x₁ t‖ ≤ 1 ∧ ‖sfPrecondGDWY P f lam β γ x₁ t‖ ≤ 1 ∧
        ‖sfPrecondGDWZ P f lam β γ x₁ t‖ ≤ 1 := fun t ht ↦ by
    obtain ⟨hx0, hz0, hx1_le, hz1_le⟩ := hcoord ht
    have hnx := hnorm_le _ hx0 hx1_le; have hnz := hnorm_le _ hz0 hz1_le
    refine ⟨hnx, ?_, hnz⟩
    rw [sfPrecondGDWY_def, sfY_def, ← sfPrecondGDWX_def, ← sfPrecondGDWZ_def]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]; norm_num [β]; linarith
  have hnot_div : ¬ Tendsto (fun t ↦ ‖sfPrecondGDWX P f lam β γ x₁ t‖) atTop atTop := fun hdiv ↦ by
    obtain ⟨t, ht2, ht1⟩ := ((hdiv.eventually_ge_atTop 2).and (eventually_ge_atTop 1)).exists
    linarith [(hbdd t ht1).1]
  exact ⟨hPPos, hHPos, hHSymm, by norm_num [lam], by norm_num [β], by norm_num [β],
    by norm_num [γ], hsharp, hgrad_ne, hreg_ne, hbdd, hnot_div⟩

/-- Concrete $2 \times 2$ non-diagonal SPD preconditioner and Hessian witness satisfying all
hypotheses and divergence conclusion of `stability_sfPrecondGDW` simultaneously. -/
theorem exists_intended_stability_sfPrecondGDW_witness :
    ∃ (P H : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)) (c₀ lam β γ : ℝ)
      (x₁ : EuclideanSpace ℝ (Fin 2)),
      P.PosDef ∧ ¬ P.IsDiag ∧ H.PosDef ∧ ¬ H.IsDiag ∧ H.IsSymm ∧ g ≠ 0 ∧
        0 < lam ∧ 0 ≤ β ∧ β < 1 ∧ 0 < γ ∧
        2 / ((1 - β) * γ) - lam < preconditionedSharpness P H ∧
        (∃ q : EuclideanSpace ℝ (Fin 2),
          (P⁻¹ * H).toEuclideanLin q = preconditionedSharpness P H • q ∧
            ⟪q, H.toEuclideanLin x₁ + g + lam • P.toEuclideanLin x₁⟫_ℝ ≠ 0) ∧
        Tendsto (fun t ↦ ‖sfPrecondGDWX P (quadraticObjective H g c₀) lam β γ x₁ t‖)
          atTop atTop := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 16 else if i = 1 ∧ j = 1 then 5 else 8
  let g : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hPSymm : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have hHSymm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
  have hPPos : P.PosDef := posDef_of_symm_fin_two hPSymm fun v hv ↦ by
    have hexp : star v ⬝ᵥ (P *ᵥ v) = v 0 ^ 2 + (v 0 + v 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, P, Matrix.of_apply]
      norm_num; ring
    rw [hexp]; by_contra! hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
    have hv01 : v 0 + v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
    rcases hv with h0 | h1; · exact h0 hv0
    · exact h1 (by linarith)
  have hHPos : H.PosDef := posDef_of_symm_fin_two hHSymm fun v hv ↦ by
    have hexp : star v ⬝ᵥ (H *ᵥ v) = (4 * v 0 + 2 * v 1) ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, H, Matrix.of_apply]
      norm_num; ring
    rw [hexp]; by_contra! hle
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (4 * v 0 + 2 * v 1), sq_nonneg (v 1)]
    have hv01 : 4 * v 0 + 2 * v 1 = 0 := by
      nlinarith [sq_nonneg (4 * v 0 + 2 * v 1), sq_nonneg (v 1)]
    rcases hv with h0 | h1; · exact h0 (by linarith)
    · exact h1 hv1
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
  have hPinv : P⁻¹ = Pinv := by
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPinvHq : (P⁻¹ * H).toEuclideanLin q = (8 : ℝ) • q := by
    rw [hPinv]; ext i; rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Fin.sum_univ_two]; fin_cases i <;>
      simp [Pinv, H, q, Matrix.mul_apply, Fin.sum_univ_two, PiLp.smul_apply] <;> norm_num
  have hqTil_ne : (CFC.sqrt P).toEuclideanLin q ≠ 0 := fun h0 ↦ by
    have hq0 : hPPos.invSqrt.toEuclideanLin ((CFC.sqrt P).toEuclideanLin q) = 0 := by
      rw [h0, map_zero]
    rw [← toEuclideanLin_mul_apply, hPPos.invSqrt_mul_sqrt, toEuclideanLin_one_apply] at hq0
    have h0' := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hq0; norm_num [q] at h0'
  have hsharp_eq : preconditionedSharpness P H = 8 := by
    let M := hPPos.invSqrt * H * hPPos.invSqrt
    have hMSymm : M.IsSymm := hPPos.isSymm_invSqrt_mul_mul_invSqrt hHSymm
    rw [preconditionedSharpness_eq_sharpness_invSqrt_conj hPPos H]
    have hq_M := (inv_mul_toEuclideanLin_eq_smul_iff hPPos H q 8).mp hPinvHq
    have h8_le : (8 : ℝ) ≤ sharpness M := (isGreatest_spectrum_sharpness hMSymm).2
      (mem_spectrum_of_toEuclideanLin_eq_smul hMSymm hqTil_ne hq_M)
    obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_top_eigenvector hMSymm
    let v : EuclideanSpace ℝ (Fin 2) := hPPos.invSqrt.toEuclideanLin u
    have hvP : ⟪v, P.toEuclideanLin v⟫_ℝ = 1 := by
      rw [← norm_sqrt_toEuclideanLin_sq hPPos v]; dsimp [v]
      rw [← toEuclideanLin_mul_apply, hPPos.sqrt_mul_invSqrt, toEuclideanLin_one_apply, hu_norm]
      norm_num
    have hu_rayleigh : ⟪v, H.toEuclideanLin v⟫_ℝ = sharpness M := by
      have h1 : ⟪u, M.toEuclideanLin u⟫_ℝ = sharpness M := by
        rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; norm_num
      rw [← h1]; dsimp [M, v]; rw [← inner_toEuclideanLin_symm hPPos.isSymm_invSqrt u,
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    have hsos : 8 * ⟪v, P.toEuclideanLin v⟫_ℝ - ⟪v, H.toEuclideanLin v⟫_ℝ = 3 * v 1 ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, star_trivial, ← Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, P, H, Matrix.of_apply]; norm_num; ring
    rw [hvP, mul_one, hu_rayleigh] at hsos; nlinarith [sq_nonneg (v 1)]
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0; norm_num [g] at h
  have hinit_q :
      ⟪q, H.toEuclideanLin !₂[1, 1] + g + (1 : ℝ) • P.toEuclideanLin !₂[1, 1]⟫_ℝ ≠ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      P, H, q, g, Matrix.of_apply]; norm_num
  have hsharp : 2 / ((1 - (1 / 2 : ℝ)) * 1) - 1 < preconditionedSharpness P H := by
    rw [hsharp_eq]; norm_num
  refine ⟨P, H, g, 1, 1, 1 / 2, 1, !₂[1, 1], hPPos,
    fun hd ↦ by have h := hd (by decide : (0 : Fin 2) ≠ 1); norm_num [P] at h,
    hHPos, fun hd ↦ by have h := hd (by decide : (0 : Fin 2) ≠ 1); norm_num [H] at h,
    hHSymm, hg_ne, by norm_num, by norm_num, by norm_num, by norm_num, hsharp,
    ⟨q, hsharp_eq ▸ hPinvHq, hinit_q⟩,
    (stability_sfPrecondGDW hPPos hHSymm g 1 1 (by norm_num) (by norm_num) (by norm_num)
      hsharp ⟨q, hsharp_eq ▸ hPinvHq, hinit_q⟩).1⟩

end Papers.arxiv_2507_09846
