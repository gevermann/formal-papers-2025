module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2502_05128.TensorMatrix
public import Papers.arxiv_2502_05128.VLineToRay

import PaperLib.Analysis.RadonTransform.GaussianInversion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Integrable
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Full-Data Inversion for Generalized V-Line Transforms in $\mathbb{R}^2$

This module completes the full-data recovery of a smooth compactly supported symmetric $m$-tensor
field $\mathbf{f} \in C_0^\infty(\mathbb{D}_{R \sin \theta}; S^m(\mathbb{R}^2))$ from its
longitudinal, transverse, and mixed V-line transforms
$(\mathcal{L}\mathbf{f}, \mathcal{T}\mathbf{f}, \{\mathcal{M}^{(k)}\mathbf{f}\}_{1 \le k \le m-1})$
on $[0, 2\pi) \times [0, 2R]$ under standard Lean axioms, building on `VLineToRay` and
`TensorMatrix`:

1. **Planar Fourier projection-slice and Radon inversion**: `fourier_scalarRadonTransform_eq`,
   `fourier_scalarRadonTransform_eq_fourier`, `reconstructFromScalarRadon`,
   `reconstructFromScalarRadon_eq`, and `eq_zero_of_scalarRadonTransform_eq_zero`.
2. **Normal-operator bridge and half-Laplacian Radon inversion**: `invSqrtLaplacian`,
   `integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian`, `sqrtLaplacian`,
   `sqrtLaplacian_invSqrtLaplacian_eq`, `sqrtLaplacian_integral_scalarRadonTransform_eq` (the
   repaired prefactor $\frac{1}{4\pi}$), and the compactly supported counterexample
   `exists_smoothCompact_radon_two_pi_inv_factor_ne` refuting the $\frac{1}{2\pi}$ prefactor.
3. **Full-data V-line tensor reconstruction and uniqueness**: `vlineDataAt`,
   `reconstructMixedRay`, `reconstructTensorFromVLine`, `full_data_recovery_explicit`,
   `full_data_recovery_unique`, `eq_zero_of_vlineTransform_eq_zero`, and the non-vacuity witness
   `exists_full_data_recovery_witness`.

## Source correspondence

From `main.tex` (Section 2.2 Theorem `th:full data recovery` and
Section 3 equation (25)):
- Planar Fourier-slice Radon inversion: `fourier_scalarRadonTransform_eq`,
  `reconstructFromScalarRadon`, `reconstructFromScalarRadon_eq`,
  `eq_zero_of_scalarRadonTransform_eq_zero`.
- Normal-operator half-Laplacian inversion (eq. (25) repaired): `invSqrtLaplacian`,
  `integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian`, `sqrtLaplacian`,
  `sqrtLaplacian_invSqrtLaplacian_eq`, `sqrtLaplacian_integral_scalarRadonTransform_eq`, and
  `exists_smoothCompact_radon_two_pi_inv_factor_ne`.
- Full-data V-line tensor inversion: `vlineDataAt`, `reconstructMixedRay`, `reconstructMixedRay_eq`,
  `reconstructTensorFromVLine`, `full_data_recovery_explicit`, `full_data_recovery_unique`,
  `eq_zero_of_vlineTransform_eq_zero`, `exists_full_data_recovery_witness`.
-/

@[expose] public section

open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2502_05128

section PlanarRadonAndFullRecovery

private lemma continuous_rayUnitNormal : Continuous rayUnitNormal :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)

private lemma eq_norm_smul_rayUnitNormal_arg (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ = ‖ξ‖ • rayUnitNormal (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)) := by
  let z : ℂ := (ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I
  have hz_norm : ‖z‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg ξ)).mp (by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two])
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hz_ne : z ≠ 0 := fun hz0 ↦ hξ (norm_eq_zero.mp (by rw [← hz_norm, hz0, norm_zero]))
    ext i; fin_cases i
    · have hcos : Real.cos (Complex.arg z) = ξ 0 / ‖ξ‖ := by
        simpa [z, hz_norm] using Complex.cos_arg hz_ne
      change ξ 0 = ‖ξ‖ * (rayUnitNormal (Complex.arg z)) 0
      rw [rayUnitNormal_zero, hcos]; field_simp [norm_ne_zero_iff.mpr hξ]
    · have hsin : Real.sin (Complex.arg z) = ξ 1 / ‖ξ‖ := by
        simpa [z, hz_norm] using Complex.sin_arg z
      change ξ 1 = ‖ξ‖ * (rayUnitNormal (Complex.arg z)) 1
      rw [rayUnitNormal_one, hsin]; field_simp [norm_ne_zero_iff.mpr hξ]

private lemma fourier_smul_rayUnitNormal_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : MeasureTheory.Integrable g) (α ρ : ℝ) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g x : ℂ)) (ρ • rayUnitNormal α) =
      (MeasureTheory.cosineFourierTransform1D (scalarRadonTransform g α) (2 * Real.pi * ρ) : ℂ) -
      Complex.I *
        (MeasureTheory.sineFourierTransform1D (scalarRadonTransform g α) (2 * Real.pi * ρ) : ℂ)
          := by
  let gPair : ℝ × ℝ → ℝ := fun xy ↦ g (MeasureTheory.planarEuclideanEquiv xy)
  have hgPair : MeasureTheory.Integrable gPair :=
    (MeasureTheory.measurePreserving_planarEuclideanEquiv.integrable_comp_emb
      MeasureTheory.planarEuclideanEquiv.toHomeomorph.measurableEmbedding).mpr hg
  have hrad : scalarRadonTransform g α = MeasureTheory.planarRadonTransform gPair α :=
    funext fun p ↦ scalarRadonTransform_eq_planarRadonTransform g α p
  have hcos := MeasureTheory.cosineFourierTransform1D_planarRadonTransform hgPair α
    (2 * Real.pi * ρ)
  have hsin := MeasureTheory.sineFourierTransform1D_planarRadonTransform hgPair α
    (2 * Real.pi * ρ)
  rw [← hrad] at hcos hsin
  let phase : ℝ × ℝ → ℝ := fun xy ↦ 2 * Real.pi * ρ * (xy.1 * Real.cos α + xy.2 * Real.sin α)
  have h2d : 𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g x : ℂ)) (ρ • rayUnitNormal α) =
      ∫ xy : ℝ × ℝ, (gPair xy : ℂ) * Complex.exp (-Complex.I * (phase xy : ℂ)) := by
    let e := MeasureTheory.planarEuclideanEquiv.toHomeomorph.toMeasurableEquiv
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_planarEuclideanEquiv
    rw [Real.fourier_eq', ← hmp.integral_comp']
    refine MeasureTheory.integral_congr_ae (.of_forall fun xy ↦ ?_)
    dsimp only
    have h0 : (e xy).ofLp 0 = xy.1 := rfl
    have h1 : (e xy).ofLp 1 = xy.2 := rfl
    have hinner : inner ℝ (e xy) (ρ • rayUnitNormal α) =
        ρ * (xy.1 * Real.cos α + xy.2 * Real.sin α) := by
      rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [rayUnitNormal_zero, rayUnitNormal_one, h0, h1, star_trivial]; ring
    rw [smul_eq_mul, mul_comm _ (g (e xy) : ℂ), hinner]
    congr 2; simp only [phase]; push_cast; ring
  have hint_c : MeasureTheory.Integrable
      (fun xy : ℝ × ℝ ↦ (gPair xy : ℂ) * Complex.exp (-Complex.I * (phase xy : ℂ))) := by
    refine (Complex.ofRealCLM.integrable_comp hgPair).mul_bdd (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun xy ↦ ?_)
    rw [show -Complex.I * (phase xy : ℂ) = ((-phase xy : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I (-phase xy)).le
  have hexp : ∀ xy : ℝ × ℝ, Complex.exp (-Complex.I * (phase xy : ℂ)) =
      (Real.cos (phase xy) : ℂ) - Complex.I * (Real.sin (phase xy) : ℂ) := fun xy ↦ by
    rw [show -Complex.I * (phase xy : ℂ) = ((-phase xy : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  rw [h2d, hcos, hsin]
  have hre_comm := Complex.reCLM.integral_comp_comm hint_c
  have him_comm := Complex.imCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_comm him_comm
  apply Complex.ext
  · rw [← hre_comm]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
    refine MeasureTheory.integral_congr_ae (.of_forall fun xy ↦ ?_)
    dsimp only; rw [hexp xy]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, sub_self]; ring
  · rw [← him_comm]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      one_mul, Complex.ofReal_re, zero_mul, add_zero, zero_sub, zero_add]
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (.of_forall fun xy ↦ ?_)
    dsimp only; rw [hexp xy]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.I_re,
      Complex.I_im, one_mul, zero_mul, zero_sub]; ring

private lemma fourier_scalarRadonTransform_eq_fourier_all {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : MeasureTheory.Integrable g) (α ρ : ℝ) :
    𝓕 (fun p : ℝ ↦ (scalarRadonTransform g α p : ℂ)) ρ =
      𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g x : ℂ)) (ρ • rayUnitNormal α) := by
  let gPair : ℝ × ℝ → ℝ := fun xy ↦ g (MeasureTheory.planarEuclideanEquiv xy)
  have hgPair : MeasureTheory.Integrable gPair :=
    (MeasureTheory.measurePreserving_planarEuclideanEquiv.integrable_comp_emb
      MeasureTheory.planarEuclideanEquiv.toHomeomorph.measurableEmbedding).mpr hg
  have hrad_int : MeasureTheory.Integrable (scalarRadonTransform g α) :=
    (funext fun p ↦ scalarRadonTransform_eq_planarRadonTransform g α p) ▸
      MeasureTheory.integrable_planarRadonTransform hgPair α
  rw [fourier_smul_rayUnitNormal_eq hg α ρ,
    ← MeasureTheory.angularFourier1D_ofReal_eq hrad_int (2 * Real.pi * ρ),
    MeasureTheory.angularFourier1D_eq_fourier]
  field_simp [Real.two_pi_pos.ne']

/-- Two-dimensional Fourier projection-slice theorem for `scalarRadonTransform` in cosine and sine
Fourier form. -/
theorem fourier_scalarRadonTransform_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : MeasureTheory.Integrable g) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g x : ℂ)) ξ =
      (MeasureTheory.cosineFourierTransform1D
        (scalarRadonTransform g (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
        (2 * Real.pi * ‖ξ‖) : ℂ) -
      Complex.I * (MeasureTheory.sineFourierTransform1D
        (scalarRadonTransform g (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
        (2 * Real.pi * ‖ξ‖) : ℂ) := by
  conv_lhs => rw [eq_norm_smul_rayUnitNormal_arg ξ]
  exact fourier_smul_rayUnitNormal_eq hg _ _

/-- Unitary 1D Fourier projection-slice identity for `scalarRadonTransform`. -/
theorem fourier_scalarRadonTransform_eq_fourier {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : MeasureTheory.Integrable g) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (g x : ℂ)) ξ =
      𝓕 (fun p : ℝ ↦
        (scalarRadonTransform g (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)) p : ℂ))
        ‖ξ‖ := by
  conv_lhs => rw [eq_norm_smul_rayUnitNormal_arg ξ]
  exact (fourier_scalarRadonTransform_eq_fourier_all hg _ _).symm

/-- Explicit Fourier-slice planar Radon inversion operator reconstructing $g(x)$ from its
planar Radon transform $\mathcal{R}g(\psi, p)$. -/
noncomputable def reconstructFromScalarRadon (Rg : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    (MeasureTheory.cosineFourierTransform1D
      (Rg (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
      (2 * Real.pi * ‖ξ‖) : ℂ) -
    Complex.I * (MeasureTheory.sineFourierTransform1D
      (Rg (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
      (2 * Real.pi * ‖ξ‖) : ℂ)) x).re

lemma reconstructFromScalarRadon_def (Rg : ℝ → ℝ → ℝ) :
    reconstructFromScalarRadon Rg = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (MeasureTheory.cosineFourierTransform1D
          (Rg (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
          (2 * Real.pi * ‖ξ‖) : ℂ) -
        Complex.I * (MeasureTheory.sineFourierTransform1D
          (Rg (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
          (2 * Real.pi * ‖ξ‖) : ℂ)) x).re := rfl

@[simp, grind =]
theorem reconstructFromScalarRadon_apply (Rg : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructFromScalarRadon Rg x =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (MeasureTheory.cosineFourierTransform1D
          (Rg (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
          (2 * Real.pi * ‖ξ‖) : ℂ) -
        Complex.I * (MeasureTheory.sineFourierTransform1D
          (Rg (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
          (2 * Real.pi * ‖ξ‖) : ℂ)) x).re := rfl

/-- Exactness of `reconstructFromScalarRadon` for continuous integrable functions whose 2D Fourier
transform is integrable. -/
theorem reconstructFromScalarRadon_eq_of_integrable_fourier
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g)
    (hg_int : MeasureTheory.Integrable g)
    (hg_fourier : MeasureTheory.Integrable (𝓕 (fun y ↦ (g y : ℂ))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructFromScalarRadon (scalarRadonTransform g) x = g x := by
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ (g y : ℂ)
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp hg_cont
  have hG_int : MeasureTheory.Integrable G := Complex.ofRealCLM.integrable_comp hg_int
  have hslice : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (MeasureTheory.cosineFourierTransform1D
        (scalarRadonTransform g (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
        (2 * Real.pi * ‖ξ‖) : ℂ) -
      Complex.I * (MeasureTheory.sineFourierTransform1D
        (scalarRadonTransform g (Complex.arg ((ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I)))
        (2 * Real.pi * ‖ξ‖) : ℂ)) = 𝓕 G :=
    funext fun ξ ↦ (fourier_scalarRadonTransform_eq hg_int ξ).symm
  rw [reconstructFromScalarRadon_apply, hslice, hG_cont.fourierInv_fourier_eq hG_int hg_fourier]
  rfl

/-- Exactness of `reconstructFromScalarRadon` for smooth compactly supported scalar functions on
$\mathbb{R}^2$. -/
theorem reconstructFromScalarRadon_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructFromScalarRadon (scalarRadonTransform g) x = g x :=
  reconstructFromScalarRadon_eq_of_integrable_fourier hg_diff.continuous
    (hg_diff.continuous.integrable_of_hasCompactSupport hg_supp)
    ((Complex.ofRealCLM.contDiff.comp hg_diff).integrable_fourier_of_hasCompactSupport
      (hg_supp.comp_left rfl))
    x

/-- Uniqueness of `scalarRadonTransform`: a continuous integrable function on $\mathbb{R}^2$ whose
planar Radon transform vanishes identically is zero. -/
theorem eq_zero_of_scalarRadonTransform_eq_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : Continuous g) (hg_int : MeasureTheory.Integrable g)
    (hRg : ∀ ψ p : ℝ, scalarRadonTransform g ψ p = 0) :
    g = 0 := by
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ (g y : ℂ)
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp hg_cont
  have hG_int : MeasureTheory.Integrable G := Complex.ofRealCLM.integrable_comp hg_int
  have hG_fourier : 𝓕 G = 0 := by
    ext ξ
    rw [fourier_scalarRadonTransform_eq hg_int ξ]
    simp [hRg]
  have hG_zero : G = 0 := Continuous.eq_zero_of_fourier_eq_zero hG_cont hG_int hG_fourier
  ext x
  exact Complex.ofReal_eq_zero.mp (congr_fun hG_zero x)

/-- Inverse half-Laplacian $(-\Delta)^{-1/2} g(x)$ on $\mathbb{R}^n$, defined via the unitary
Fourier symbol $\sigma_{-1/2}(\xi) = (2\pi \|\xi\|)^{-1}$. -/
noncomputable def invSqrtLaplacian {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
      𝓕 (fun y ↦ (g y : ℂ)) ξ) x).re

lemma invSqrtLaplacian_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    invSqrtLaplacian g = fun x : EuclideanSpace ℝ (Fin n) ↦
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (g y : ℂ)) ξ) x).re := rfl

@[simp, grind =]
theorem invSqrtLaplacian_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invSqrtLaplacian g x =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (g y : ℂ)) ξ) x).re := rfl

private lemma fractionalLaplacianSymbol_neg_one_half {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ = (2 * Real.pi * ‖ξ‖)⁻¹ := by
  rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]

private lemma planarEuclideanEquiv_polarCoord_symm (p : ℝ × ℝ) :
    MeasureTheory.planarEuclideanEquiv (polarCoord.symm p) = p.1 • rayUnitNormal p.2 := by
  ext i
  fin_cases i <;>
    simp [polarCoord, MeasureTheory.planarEuclideanEquiv_apply, rayUnitNormal_zero,
      rayUnitNormal_one]

private lemma integral_planarEuclideanEquiv_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    (∫ xy : ℝ × ℝ, f (MeasureTheory.planarEuclideanEquiv xy)) = ∫ x, f x := by
  let e := MeasureTheory.planarEuclideanEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_planarEuclideanEquiv
  exact hmp.integral_comp' f

private lemma integral_Ioi_add_neg_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    (∫ r : ℝ, f r) = (∫ r in Set.Ioi (0 : ℝ), f r) + ∫ r in Set.Ioi (0 : ℝ), f (-r) := by
  have hc := MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf
  have hae : (Set.Ioi (0 : ℝ))ᶜ =ᵐ[MeasureTheory.volume] Set.Iio (0 : ℝ) :=
    Filter.Eventually.mono
      (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ))) fun r hr ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, not_lt] at hr ⊢
        exact ⟨fun hle ↦ lt_of_le_of_ne hle hr, fun hlt ↦ hlt.le⟩
  have hneg : (∫ r in Set.Iio (0 : ℝ), f r) = ∫ r in Set.Ioi (0 : ℝ), f (-r) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self ((Set.Iio (0 : ℝ)).indicator f)]
    refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr : 0 < r <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr]
  rw [MeasureTheory.setIntegral_congr_set hae, hneg] at hc; exact hc.symm

private lemma integrable_invSqrtSymbol_of_contDiff_compact {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (g y : ℂ)) ξ) MeasureTheory.volume := by
  have hg₁ : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_diff.continuous.integrable_of_hasCompactSupport hg_supp
  have hf_four : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖) MeasureTheory.volume :=
    ((Complex.ofRealCLM.contDiff.comp hg_diff).integrable_fourier_of_hasCompactSupport
      (hg_supp.comp_left rfl)).norm
  have hf_cont : Continuous (𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (g y : ℂ))) :=
    (Complex.ofRealCLM.integrable_comp hg₁).continuous_fourier
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun y ↦ (g y : ℂ)) ξ)
      MeasureTheory.volume := by
    simp_rw [fractionalLaplacianSymbol_neg_one_half, smul_eq_mul]
    exact (Complex.continuous_ofReal.measurable.comp
      (continuous_const.mul continuous_norm).measurable.inv).aestronglyMeasurable.mul
      hf_cont.aestronglyMeasurable
  rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self (Metric.ball 0 1),
    MeasureTheory.integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hball : MeasureTheory.IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ - 0‖⁻¹)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) MeasureTheory.volume := by
      rw [TauCeti.integrableOn_fun_norm_sub_addHaar (μ := MeasureTheory.volume)
        (f := fun r : ℝ ↦ r⁻¹), finrank_euclideanSpace, Fintype.card_fin]
      exact (MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)
        (C := (1 : ℝ))).congr_fun (fun r hr ↦ by rw [pow_one, smul_eq_mul,
          mul_inv_cancel₀ hr.1.ne'])
        measurableSet_Ioo
    refine (hball.const_mul ((2 * Real.pi)⁻¹ * ∫ y, ‖(g y : ℂ)‖)).mono' hmeas.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball fun ξ _ ↦ ?_)
    rw [fractionalLaplacianSymbol_neg_one_half, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), sub_zero]
    have hfb : ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖ ≤ ∫ y, ‖(g y : ℂ)‖ :=
      Real.norm_fourier_le_integral_norm _ ξ
    calc (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖
        = ((2 * Real.pi)⁻¹ * ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖) * ‖ξ‖⁻¹ := by rw [mul_inv]; ring
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ y, ‖(g y : ℂ)‖) * ‖ξ‖⁻¹ := by gcongr
  · refine (hf_four.const_mul (2 * Real.pi)⁻¹).integrableOn.mono' hmeas.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball.compl fun ξ hξ ↦ ?_)
    have hge1 : 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    rw [fractionalLaplacianSymbol_neg_one_half, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ Real.two_pi_pos (le_mul_of_one_le_right Real.two_pi_pos.le hge1)) (norm_nonneg _)

private lemma continuous_scalarRadonTransform_of_contDiff_compact
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (α : ℝ) : Continuous (scalarRadonTransform g α) := by
  obtain ⟨M, hM⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by linarith [le_max_right M 0]
  have hg_zero : ∀ y : EuclideanSpace ℝ (Fin 2), M' ≤ ‖y‖ → g y = 0 := fun y hy ↦ by
    apply image_eq_zero_of_notMem_tsupport; intro hm
    have hcb := mem_closedBall_zero_iff.mp (hM hm); linarith [le_max_left M 0]
  have hrad_eq : ∀ p : ℝ, scalarRadonTransform g α p =
      ∫ t in (-M')..M', g (p • rayUnitNormal α + t • rayUnitTangent α) := fun p ↦ by
    rw [scalarRadonTransform_apply, intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have ht_abs : M' ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl h2.le)
    have hsq : M' ^ 2 ≤ ‖p • rayUnitNormal α + t • rayUnitTangent α‖ ^ 2 := by
      rw [norm_sq_rayLinePoint, ← sq_abs t]
      linarith [sq_nonneg p, pow_le_pow_left₀ hM'_pos.le ht_abs 2]
    exact hg_zero _ (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq)
  rw [show scalarRadonTransform g α =
      fun p : ℝ ↦ ∫ t in (-M')..M', g (p • rayUnitNormal α + t • rayUnitTangent α) from
    funext hrad_eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p t : ℝ ↦ g (p • rayUnitNormal α + t • rayUnitTangent α))
    (hg_diff.continuous.comp ((continuous_fst.smul continuous_const).add
      (continuous_snd.smul continuous_const))) (-M') M'

/-- Backprojection identity bridging the angular integral of `scalarRadonTransform g` to the
inverse half-Laplacian $(-\Delta)^{-1/2} g$:
$\int_0^{2\pi} \mathcal{R}g(\alpha, \langle x, \mathbf{w}(\alpha) \rangle)\,d\alpha =
4\pi (-\Delta)^{-1/2} g(x)$. -/
theorem integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      scalarRadonTransform g α (inner ℝ x (rayUnitNormal α))) =
      4 * Real.pi * invSqrtLaplacian g x := by
  have hg₁ : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_diff.continuous.integrable_of_hasCompactSupport hg_supp
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := 𝓕 (fun y ↦ (g y : ℂ))
  have hF_cont : Continuous F := (Complex.ofRealCLM.integrable_comp hg₁).continuous_fourier
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le
    (Complex.ofRealCLM.contDiff.comp hg_diff) (hg_supp.comp_left rfl) 2
  have hF_bd : ∀ (r α : ℝ), ‖F (r • rayUnitNormal α)‖ ≤ C * (1 + r ^ 2)⁻¹ := fun r α ↦ by
    have hnorm : ‖r • rayUnitNormal α‖ = |r| := by
      rw [norm_smul, Real.norm_eq_abs, norm_rayUnitNormal, mul_one]
    have h1 : 1 + r ^ 2 ≤ (1 + |r|) ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
    have hle : (1 + r ^ 2) * ‖F (r • rayUnitNormal α)‖ ≤ C :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hnorm ▸ hC (r • rayUnitNormal α))
    rw [← div_eq_mul_inv]; exact (le_div_iff₀' (by positivity)).mpr hle
  let φ : ℝ → ℝ → ℂ := fun α r ↦
    𝐞 (r * inner ℝ x (rayUnitNormal α)) • F (r • rayUnitNormal α)
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (𝐞 (p.2 * inner ℝ x (rayUnitNormal p.1)) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_snd.mul
        (continuous_const.inner (continuous_rayUnitNormal.comp continuous_fst))))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ F (p.2 • rayUnitNormal p.1)) :=
      hF_cont.comp (continuous_snd.smul (continuous_rayUnitNormal.comp continuous_fst))
    exact h1.mul h2
  have hφ_int : ∀ α : ℝ, MeasureTheory.Integrable (φ α) MeasureTheory.volume := fun α ↦
    (integrable_inv_one_add_sq.const_mul C).mono'
      (hφ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun r ↦ by rw [Circle.norm_smul]; exact hF_bd r α)
  let I : ℝ → ℝ := fun α ↦ (∫ r in Set.Ioi (0 : ℝ), φ α r).re
  have hrad_split : ∀ α : ℝ,
      scalarRadonTransform g α (inner ℝ x (rayUnitNormal α)) = I α + I (α + Real.pi) := fun α ↦ by
    have hrad_cont := continuous_scalarRadonTransform_of_contDiff_compact hg_diff hg_supp α
    have hrad_int : MeasureTheory.Integrable (scalarRadonTransform g α) := by
      let gPair : ℝ × ℝ → ℝ := fun xy ↦ g (MeasureTheory.planarEuclideanEquiv xy)
      have hgPair : MeasureTheory.Integrable gPair :=
        (MeasureTheory.measurePreserving_planarEuclideanEquiv.integrable_comp_emb
          MeasureTheory.planarEuclideanEquiv.toHomeomorph.measurableEmbedding).mpr hg₁
      exact (funext fun p ↦ scalarRadonTransform_eq_planarRadonTransform g α p) ▸
        MeasureTheory.integrable_planarRadonTransform hgPair α
    have hslice : 𝓕 (fun p : ℝ ↦ (scalarRadonTransform g α p : ℂ)) =
        fun r ↦ F (r • rayUnitNormal α) :=
      funext (fourier_scalarRadonTransform_eq_fourier_all hg₁ α)
    have h1d_four : MeasureTheory.Integrable
        (𝓕 (fun p : ℝ ↦ (scalarRadonTransform g α p : ℂ))) := by
      rw [hslice]
      exact (integrable_inv_one_add_sq.const_mul C).mono'
        (hF_cont.comp (continuous_id.smul continuous_const)).aestronglyMeasurable
        (.of_forall fun r ↦ hF_bd r α)
    have hinv := (Complex.continuous_ofReal.comp hrad_cont).fourierInv_fourier_eq
      (Complex.ofRealCLM.integrable_comp hrad_int) h1d_four
    have hpt : scalarRadonTransform g α (inner ℝ x (rayUnitNormal α)) =
        (∫ r : ℝ, φ α r).re := by
      have hre := congrArg Complex.re (congrFun hinv (inner ℝ x (rayUnitNormal α)))
      change (𝓕⁻ (𝓕 fun p : ℝ ↦ (scalarRadonTransform g α p : ℂ))
        (inner ℝ x (rayUnitNormal α))).re =
          scalarRadonTransform g α (inner ℝ x (rayUnitNormal α)) at hre
      rw [hslice, Real.fourierInv_eq] at hre
      simpa [φ, mul_comm] using hre.symm
    have hneg_eq : (∫ r in Set.Ioi (0 : ℝ), φ α (-r)) =
        ∫ r in Set.Ioi (0 : ℝ), φ (α + Real.pi) r :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        simp only [φ, rayUnitNormal_add_pi, inner_neg_right, smul_neg, neg_smul, mul_neg, neg_mul]
    rw [hpt, integral_Ioi_add_neg_Ioi (hφ_int α), hneg_eq, Complex.add_re]
  have hI_per : Function.Periodic I (2 * Real.pi) := fun α ↦ by
    simp only [I, φ, rayUnitNormal_add_two_pi]
  have hI_cont : Continuous I :=
    Complex.continuous_re.comp (MeasureTheory.continuous_of_dominated
      (bound := fun r : ℝ ↦ C * (1 + r ^ 2)⁻¹)
      (fun α ↦ (hφ_int α).aestronglyMeasurable.restrict)
      (fun α ↦ .of_forall fun r ↦ by rw [Circle.norm_smul]; exact hF_bd r α)
      (integrable_inv_one_add_sq.const_mul C).integrableOn
      (.of_forall fun r ↦ hφ_cont.comp (continuous_id.prodMk continuous_const)))
  have hI_shift : Continuous (fun α : ℝ ↦ I (α + Real.pi)) :=
    hI_cont.comp (continuous_id.add continuous_const)
  have hrad_int_eq : (∫ α in (0 : ℝ)..(2 * Real.pi),
      scalarRadonTransform g α (inner ℝ x (rayUnitNormal α))) =
      2 * ∫ α in (-Real.pi)..Real.pi, I α := by
    simp_rw [hrad_split]
    rw [intervalIntegral.integral_add (hI_cont.intervalIntegrable _ _)
      (hI_shift.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right I Real.pi]
    have h1 := hI_per.intervalIntegral_add_eq Real.pi 0
    have h2 := hI_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add] at h1 h2
    rw [show 0 + Real.pi = Real.pi by ring,
      show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring,
      h1, ← h2, show -Real.pi + 2 * Real.pi = Real.pi by ring]; ring
  have hprod_int : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ φ p.2 p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) MeasureTheory.volume := by
    have hswap_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.2 p.1) := hφ_cont.comp continuous_swap
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.integrable_prod_iff hswap_cont.aestronglyMeasurable]
    refine ⟨.of_forall fun r ↦ (hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self, ?_⟩
    refine ((integrable_inv_one_add_sq.const_mul C).const_mul (2 * Real.pi)).integrableOn.mono'
      hswap_cont.aestronglyMeasurable.norm.integral_prod_right'
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ ?_)
    rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
    calc (∫ α in Set.Ioo (-Real.pi) Real.pi, ‖φ α r‖)
        ≤ ∫ _ in Set.Ioo (-Real.pi) Real.pi, C * (1 + r ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_mono_on
            ((hφ_cont.comp (continuous_id.prodMk continuous_const)).norm.continuousOn
              |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self)
            (MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun α _ ↦ by rw [Circle.norm_smul]; exact hF_bd r α
      _ = (2 * Real.pi) * (C * (1 + r ^ 2)⁻¹) := by
          rw [MeasureTheory.setIntegral_const,
            Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]; ring
  have hpolar : invSqrtLaplacian g x = (1 / (2 * Real.pi)) * ∫ α in (-Real.pi)..Real.pi, I α := by
    rw [invSqrtLaplacian_apply, Real.fourierInv_eq,
      ← integral_planarEuclideanEquiv_comp (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        𝐞 (inner ℝ ξ x) • ((TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • F ξ)),
      ← integral_comp_polarCoord_symm]
    have hcongr : (∫ p : ℝ × ℝ in polarCoord.target,
        p.1 • (𝐞 (inner ℝ (MeasureTheory.planarEuclideanEquiv (polarCoord.symm p)) x) •
          ((TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ)
            (MeasureTheory.planarEuclideanEquiv (polarCoord.symm p)) : ℂ) •
              F (MeasureTheory.planarEuclideanEquiv (polarCoord.symm p))))) =
        ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * φ p.2 p.1 := by
      rw [polarCoord_target]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        fun p hp ↦ ?_
      rw [planarEuclideanEquiv_polarCoord_symm, fractionalLaplacianSymbol_neg_one_half,
        norm_smul, Real.norm_of_nonneg hp.1.le, norm_rayUnitNormal, mul_one,
        inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      simp only [φ, Circle.smul_def, smul_eq_mul, Complex.real_smul]
      have hp1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.ne'
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hp1, h2pi]
    rw [hcongr, MeasureTheory.integral_const_mul, Complex.re_ofReal_mul]
    congr 1
    have hprod_res : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ φ p.2 p.1)
        ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [MeasureTheory.Measure.prod_restrict]; exact hprod_int
    have hre := Complex.reCLM.integral_comp_comm hprod_res.swap.integral_prod_left
    simp only [Complex.reCLM_apply, Function.comp_def, Prod.swap] at hre
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ ↦ φ p.2 p.1) hprod_int,
      MeasureTheory.integral_integral_swap (f := fun r α ↦ φ α r) hprod_res,
      ← hre, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hrad_int_eq, hpolar]; field_simp [Real.pi_pos.ne']; ring

private lemma integral_scalarRadonTransform_eq_two_mul_riesz_integral
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      scalarRadonTransform g α (inner ℝ x (rayUnitNormal α))) =
      2 * ∫ y : EuclideanSpace ℝ (Fin 2), ‖x - y‖⁻¹ * g y := by
  obtain ⟨M, hM⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R : ℝ := max M 0 + ‖x‖ + 1
  have hR_pos : 0 < R := by linarith [le_max_right M 0, norm_nonneg x]
  have hg_zero : ∀ z : EuclideanSpace ℝ (Fin 2), R ≤ ‖z‖ → g (x + z) = 0 := fun z hz ↦ by
    apply image_eq_zero_of_notMem_tsupport; intro hm
    have hcb := mem_closedBall_zero_iff.mp (hM hm)
    have htri := norm_sub_le (x + z) x; rw [add_sub_cancel_left] at htri
    linarith [le_max_left M 0]
  have htrans : (∫ y : EuclideanSpace ℝ (Fin 2), ‖x - y‖⁻¹ * g y) =
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖⁻¹ * g (x + z) := by
    rw [← MeasureTheory.integral_add_left_eq_self (fun y ↦ ‖x - y‖⁻¹ * g y) x]
    exact MeasureTheory.integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [sub_add_cancel_left, norm_neg])
  have hprod_int : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦ g (x + p.1 • rayUnitNormal p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) MeasureTheory.volume := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ g (x + p.1 • rayUnitNormal p.2)) :=
      hg_diff.continuous.comp (continuous_const.add
        (continuous_fst.smul (continuous_rayUnitNormal.comp continuous_snd)))
    let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi
    let S₂ : Set (ℝ × ℝ) := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) \ S₁
    have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ S₁ ∪ S₂ := fun p hp ↦
      if h : p ∈ S₁ then Or.inl h else Or.inr ⟨hp, h⟩
    have h1 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ g (x + p.1 • rayUnitNormal p.2)) S₁ :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ g (x + p.1 • rayUnitNormal p.2)) S₂ := by
      refine MeasureTheory.integrableOn_zero.congr_fun (fun p hp ↦ (hg_zero _ ?_).symm)
        ((measurableSet_Ioi.prod measurableSet_Ioo).diff (measurableSet_Icc.prod measurableSet_Icc))
      have hgt : R < p.1 := by
        by_contra hle; push Not at hle
        exact hp.2 ⟨⟨hp.1.1.le, hle⟩, Set.Ioo_subset_Icc_self hp.1.2⟩
      rw [norm_smul, Real.norm_of_nonneg hp.1.1.le, norm_rayUnitNormal, mul_one]; linarith
    exact (h1.union h2).mono_set hsub
  let J : ℝ → ℝ := fun α ↦ ∫ r in Set.Ioi (0 : ℝ), g (x + r • rayUnitNormal α)
  have hJ_eq : ∀ α : ℝ, J α = ∫ r in (0 : ℝ)..R, g (x + r • rayUnitNormal α) := fun α ↦ by
    dsimp only [J]
    rw [intervalIntegral.integral_of_le hR_pos.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr : 0 < r
    · by_cases hle : r ≤ R
      · simp [Set.indicator_of_mem, hr, hle]
      · push Not at hle
        rw [Set.indicator_of_mem hr, Set.indicator_of_notMem (by simp [hle.not_ge])]
        refine hg_zero _ ?_
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_rayUnitNormal, mul_one]; linarith
    · simp [Set.indicator_of_notMem, hr]
  have hJ_cont : Continuous J := by
    rw [show J = fun α ↦ ∫ r in (0 : ℝ)..R, g (x + r • rayUnitNormal α) from funext hJ_eq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun α r : ℝ ↦ g (x + r • rayUnitNormal α))
      (hg_diff.continuous.comp (continuous_const.add
        (continuous_snd.smul (continuous_rayUnitNormal.comp continuous_fst)))) 0 R
  have hJ_per : Function.Periodic J (2 * Real.pi) := fun α ↦ by
    simp only [J, rayUnitNormal_add_two_pi]
  have hpolar : (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖⁻¹ * g (x + z)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), J α := by
    rw [← integral_planarEuclideanEquiv_comp (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹ * g (x + z)),
      ← integral_comp_polarCoord_symm]
    have hcongr : (∫ p : ℝ × ℝ in polarCoord.target,
        p.1 • (‖MeasureTheory.planarEuclideanEquiv (polarCoord.symm p)‖⁻¹ *
          g (x + MeasureTheory.planarEuclideanEquiv (polarCoord.symm p)))) =
        ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          g (x + p.1 • rayUnitNormal p.2) := by
      rw [polarCoord_target]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        fun p hp ↦ ?_
      rw [planarEuclideanEquiv_polarCoord_symm, norm_smul, Real.norm_of_nonneg hp.1.le,
        norm_rayUnitNormal, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp.1.ne', one_mul]
    have hprod_res : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ g (x + p.1 • rayUnitNormal p.2))
        ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [MeasureTheory.Measure.prod_restrict]; exact hprod_int
    rw [hcongr, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod _ hprod_int,
      MeasureTheory.integral_integral_swap (f := fun r α ↦ g (x + r • rayUnitNormal α)) hprod_res,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper := hJ_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
    exact hper
  have hline : ∀ α : ℝ, J α + J (α + Real.pi) = ∫ r : ℝ, g (x + r • rayUnitNormal α) := fun α ↦ by
    have hint_line : MeasureTheory.Integrable (fun r : ℝ ↦ g (x + r • rayUnitNormal α)) := by
      refine (hg_diff.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
          fun r hr ↦ ?_)
      by_contra hnot
      have habs : R ≤ |r| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h2.le)
      exact Function.mem_support.mp hr (hg_zero _ (by
        change R ≤ ‖r • rayUnitNormal α‖
        rw [norm_smul, Real.norm_eq_abs, norm_rayUnitNormal, mul_one]; exact habs))
    rw [integral_Ioi_add_neg_Ioi hint_line]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [rayUnitNormal_add_pi, smul_neg, neg_smul]
  have hshift : ∀ α : ℝ,
      (∫ r : ℝ, g (x + r • rayUnitNormal (α + Real.pi / 2))) =
        scalarRadonTransform g α (inner ℝ x (rayUnitNormal α)) := fun α ↦ by
    have hrot : rayUnitNormal (α + Real.pi / 2) = rayUnitTangent α := by
      ext i; fin_cases i
      · simp [rayUnitNormal_zero, rayUnitTangent_zero, Real.cos_add_pi_div_two]
      · simp [rayUnitNormal_one, rayUnitTangent_one, Real.sin_add_pi_div_two]
    have hx_decomp : x = inner ℝ x (rayUnitNormal α) • rayUnitNormal α +
        inner ℝ x (rayUnitTangent α) • rayUnitTangent α := by
      ext i
      have h1 : inner ℝ x (rayUnitNormal α) = x 0 * Real.cos α + x 1 * Real.sin α := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [rayUnitNormal_zero, rayUnitNormal_one]; ring
      have h2 : inner ℝ x (rayUnitTangent α) = -x 0 * Real.sin α + x 1 * Real.cos α := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [rayUnitTangent_zero, rayUnitTangent_one]; ring
      have hcs := Real.sin_sq_add_cos_sq α
      fin_cases i
      · change x 0 = inner ℝ x (rayUnitNormal α) * Real.cos α +
          inner ℝ x (rayUnitTangent α) * (-Real.sin α)
        rw [h1, h2]; linear_combination -x 0 * hcs
      · change x 1 = inner ℝ x (rayUnitNormal α) * Real.sin α +
          inner ℝ x (rayUnitTangent α) * Real.cos α
        rw [h1, h2]; linear_combination -x 1 * hcs
    rw [hrot, scalarRadonTransform_apply,
      ← MeasureTheory.integral_add_left_eq_self
        (fun t : ℝ ↦ g (inner ℝ x (rayUnitNormal α) • rayUnitNormal α + t • rayUnitTangent α))
        (inner ℝ x (rayUnitTangent α))]
    refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only; congr 1
    conv_lhs => rw [hx_decomp]
    rw [add_assoc, ← add_smul]
  rw [htrans, hpolar]
  have hJ_shift : Continuous (fun α : ℝ ↦ J (α + Real.pi)) :=
    hJ_cont.comp (continuous_id.add continuous_const)
  have hsum : 2 * (∫ α in (0 : ℝ)..(2 * Real.pi), J α) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), (J α + J (α + Real.pi)) := by
    rw [intervalIntegral.integral_add (hJ_cont.intervalIntegrable _ _)
      (hJ_shift.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right J Real.pi,
      show 0 + Real.pi = Real.pi by ring,
      show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring,
      hJ_per.intervalIntegral_add_eq Real.pi 0, zero_add]; ring
  rw [hsum]
  let K : ℝ → ℝ := fun α ↦ J α + J (α + Real.pi)
  have hK_per : Function.Periodic K (2 * Real.pi) := fun α ↦ by
    dsimp only [K]
    rw [hJ_per α, show α + 2 * Real.pi + Real.pi = (α + Real.pi) + 2 * Real.pi by ring, hJ_per]
  have hK_shift : (∫ α in (0 : ℝ)..(2 * Real.pi), K (α + Real.pi / 2)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), K α := by
    rw [intervalIntegral.integral_comp_add_right K (Real.pi / 2),
      show 0 + Real.pi / 2 = Real.pi / 2 by ring,
      show 2 * Real.pi + Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring,
      hK_per.intervalIntegral_add_eq (Real.pi / 2) 0, zero_add]
  rw [← hK_shift]
  refine (intervalIntegral.integral_congr fun α _ ↦ ?_).symm
  dsimp only [K]; rw [hline, hshift]

/-- Fourier-multiplier half-Laplacian $(-\Delta)^{1/2} h(x)$ on $\mathbb{R}^n$, defined via the
unitary symbol $\sigma_{1/2}(\xi) = 2\pi \|\xi\|$. -/
noncomputable def sqrtLaplacian {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) •
      𝓕 (fun y ↦ (h y : ℂ)) ξ) x).re

lemma sqrtLaplacian_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    sqrtLaplacian h = fun x : EuclideanSpace ℝ (Fin n) ↦
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (h y : ℂ)) ξ) x).re := rfl

@[simp, grind =]
theorem sqrtLaplacian_apply {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sqrtLaplacian h x =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (h y : ℂ)) ξ) x).re := rfl

theorem sqrtLaplacian_const_mul {n : ℕ} (c : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sqrtLaplacian (fun y ↦ c * h y) x = c * sqrtLaplacian h x := by
  have hF : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ ((c * h y : ℝ) : ℂ)) ξ) =
      (c : ℂ) • fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (h y : ℂ)) ξ := by
    ext ξ
    have hsm : (fun y : EuclideanSpace ℝ (Fin n) ↦ ((c * h y : ℝ) : ℂ)) =
        (c : ℂ) • fun y ↦ (h y : ℂ) := by ext y; push_cast; rfl
    rw [hsm, Real.fourier_const_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]; ring
  rw [sqrtLaplacian_apply, sqrtLaplacian_apply, hF, Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [Pi.smul_apply]
  have hsm2 : (fun v : EuclideanSpace ℝ (Fin n) ↦
      𝐞 (inner ℝ v x) • ((c : ℂ) • ((TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) v : ℂ) •
        𝓕 (fun y ↦ (h y : ℂ)) v))) =
      fun v ↦ (c : ℂ) • (𝐞 (inner ℝ v x) •
        ((TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) v : ℂ) •
          𝓕 (fun y ↦ (h y : ℂ)) v)) := by ext v; simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hsm2, MeasureTheory.integral_smul]; simp

private lemma invSqrtLaplacian_ofReal_eq_fourierInv {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x : EuclideanSpace ℝ (Fin 2)) :
    (invSqrtLaplacian g x : ℂ) =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (g y : ℂ)) ξ) x := by
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun y ↦ (g y : ℂ)) ξ
  have hconj_e : ∀ t : ℝ, starRingEnd ℂ (𝐞 t : ℂ) = (𝐞 (-t) : ℂ) := fun t ↦ by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal, map_ofNat]
  have hconj_fourier : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      starRingEnd ℂ (𝓕 (fun y ↦ (g y : ℂ)) ξ) = 𝓕 (fun y ↦ (g y : ℂ)) (-ξ) := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, hconj_e,
      inner_neg_right, neg_neg]
  have hG_conj : ∀ ξ : EuclideanSpace ℝ (Fin 2), starRingEnd ℂ (G ξ) = G (-ξ) := fun ξ ↦ by
    simp only [G, smul_eq_mul, map_mul, Complex.conj_ofReal, hconj_fourier,
      fractionalLaplacianSymbol_neg_one_half, norm_neg]
  have hconj_inv : starRingEnd ℂ (𝓕⁻ G x) = 𝓕⁻ G x := by
    rw [Real.fourierInv_eq, ← integral_conj,
      ← MeasureTheory.integral_neg_eq_self (fun ξ ↦ 𝐞 (inner ℝ ξ x) • G ξ) MeasureTheory.volume]
    refine MeasureTheory.integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, hG_conj, hconj_e, inner_neg_left]
  rw [invSqrtLaplacian_apply]; exact Complex.conj_eq_iff_re.mp hconj_inv

private lemma fourier_invSqrtLaplacian_of_integrable {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_int : MeasureTheory.Integrable g)
    (hG : MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun y ↦ (g y : ℂ)) ξ))
    (hinv : MeasureTheory.Integrable (invSqrtLaplacian g))
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    𝓕 (fun y ↦ (invSqrtLaplacian g y : ℂ)) ξ =
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ζ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ζ : ℂ) • 𝓕 (fun y ↦ (g y : ℂ)) ζ
  have hof : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (invSqrtLaplacian g y : ℂ)) = 𝓕⁻ G :=
    funext invSqrtLaplacian_ofReal_eq_fourierInv
  have hFG_eq : 𝓕 G = fun y ↦ 𝓕⁻ G (-y) := funext fun y ↦ by
    rw [Real.fourier_eq, Real.fourierInv_eq]
    exact MeasureTheory.integral_congr_ae (.of_forall fun ζ ↦ by dsimp only; rw [inner_neg_right])
  have hFG_int : MeasureTheory.Integrable (𝓕 G) :=
    hFG_eq ▸ (hof ▸ Complex.ofRealCLM.integrable_comp hinv).comp_neg
  have hG_contAt : ContinuousAt G ξ := by
    have hF_cont := (Complex.ofRealCLM.integrable_comp hg_int).continuous_fourier
    have hsym_contAt : ContinuousAt
        (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi * ‖ζ‖)⁻¹) ξ :=
      ((continuous_const.mul continuous_norm).continuousAt).inv₀
        (mul_ne_zero Real.two_pi_pos.ne' (norm_ne_zero_iff.mpr hξ))
    have hG_eq : G = fun ζ ↦ (((2 * Real.pi * ‖ζ‖)⁻¹ : ℝ) : ℂ) * 𝓕 (fun y ↦ (g y : ℂ)) ζ := by
      ext ζ; dsimp only [G]; rw [fractionalLaplacianSymbol_neg_one_half, smul_eq_mul]
    rw [hG_eq]
    exact (Complex.continuous_ofReal.continuousAt.comp hsym_contAt).mul hF_cont.continuousAt
  rw [hof]; exact hG.fourier_fourierInv_eq hFG_int hG_contAt

/-- Exact Fourier inversion of `invSqrtLaplacian`: if $g \in C_0^\infty(\mathbb{R}^2)$
satisfies $(-\Delta)^{-1/2} g \in L^1(\mathbb{R}^2)$, then $(-\Delta)^{1/2} (-\Delta)^{-1/2} g = g$
everywhere on $\mathbb{R}^2$. -/
theorem sqrtLaplacian_invSqrtLaplacian_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hinv : MeasureTheory.Integrable (invSqrtLaplacian g))
    (x : EuclideanSpace ℝ (Fin 2)) :
    sqrtLaplacian (invSqrtLaplacian g) x = g x := by
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_diff.continuous.integrable_of_hasCompactSupport hg_supp
  have hg_four : MeasureTheory.Integrable (𝓕 (fun y ↦ (g y : ℂ))) MeasureTheory.volume :=
    (Complex.ofRealCLM.contDiff.comp hg_diff).integrable_fourier_of_hasCompactSupport
      (hg_supp.comp_left rfl)
  have hG := integrable_invSqrtSymbol_of_contDiff_compact hg_diff hg_supp
  have hae : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (invSqrtLaplacian g y : ℂ)) ξ) =ᵐ[MeasureTheory.volume]
      𝓕 (fun y ↦ (g y : ℂ)) := by
    have hne : ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))),
        ξ ≠ 0 := MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 0)
    filter_upwards [hne] with ξ hξ
    rw [fourier_invSqrtLaplacian_of_integrable hg_int hG hinv hξ,
      TauCeti.PDE.fractionalLaplacianSymbol_one_half,
      fractionalLaplacianSymbol_neg_one_half, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hnz : (2 * Real.pi * ‖ξ‖ : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero Real.two_pi_pos.ne' (norm_ne_zero_iff.mpr hξ)
    push_cast; rw [mul_inv_cancel₀ hnz, one_mul]
  rw [sqrtLaplacian_apply, Real.fourierInv_eq,
    MeasureTheory.integral_congr_ae (by filter_upwards [hae] with ξ hξ; rw [hξ]),
    ← Real.fourierInv_eq]
  change (𝓕⁻ (𝓕 (Complex.ofReal ∘ g)) x).re = g x
  rw [(Complex.continuous_ofReal.comp hg_diff.continuous).fourierInv_fourier_eq
    (Complex.ofRealCLM.integrable_comp hg_int) hg_four]
  rfl

/-- **Repaired normal-operator Radon inversion formula**: on smooth compactly supported
functions $g \in C_0^\infty(\mathbb{R}^2)$ with $(-\Delta)^{-1/2} g \in L^1(\mathbb{R}^2)$,
$\frac{1}{4\pi} (-\Delta)^{1/2} \int_0^{2\pi} \mathcal{R} g(\alpha,
\langle \cdot, \mathbf{w}(\alpha) \rangle)\,d\alpha = g(x)$ everywhere on $\mathbb{R}^2$. -/
theorem sqrtLaplacian_integral_scalarRadonTransform_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hinv : MeasureTheory.Integrable (invSqrtLaplacian g))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / (4 * Real.pi)) * sqrtLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) x = g x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) =
      fun y ↦ (4 * Real.pi) * invSqrtLaplacian g y :=
    funext (integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian hg_diff hg_supp)
  rw [hfun, sqrtLaplacian_const_mul, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul,
    sqrtLaplacian_invSqrtLaplacian_eq hg_diff hg_supp hinv x]

private lemma inv_norm_sub_bound {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) (hy : ‖y‖ ≤ 1 / 2) :
    |‖x - y‖⁻¹ - ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * inner ℝ x y| ≤ (3 / 2 : ℝ) * (‖x‖ ^ 3)⁻¹ := by
  set r : ℝ := ‖x‖; set d : ℝ := ‖x - y‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hx
  have hd_lo : r / 2 ≤ d := by have := norm_sub_norm_le x y; linarith
  have hd_pos : 0 < d := by linarith
  have hd_hi : d ≤ 3 * r / 2 := by have := norm_sub_le x y; linarith
  have hrad_lo : 3 * r / 2 ≤ r + d := by linarith
  have hrad_pos : 0 < r + d := by positivity
  have hdiff_abs : |r - d| ≤ 1 / 2 := by
    have h := abs_norm_sub_norm_le x (x - y); rw [sub_sub_cancel] at h; exact h.trans hy
  have hr2d2 : r ^ 2 - d ^ 2 = 2 * inner ℝ x y - ‖y‖ ^ 2 := by
    have := norm_sub_sq_real x y; linarith
  have hid : d⁻¹ - r⁻¹ - (r ^ 3)⁻¹ * inner ℝ x y = (-(‖y‖ ^ 2)) / (r * d * (r + d)) +
      inner ℝ x y * ((r - d) * (2 * r + d) / (r ^ 3 * d * (r + d))) := by
    field_simp [hr_pos.ne', hd_pos.ne', hrad_pos.ne']; nlinarith [hr2d2]
  have hden_ge : 3 * r ^ 3 / 4 ≤ r * d * (r + d) := by
    calc 3 * r ^ 3 / 4 = r * (r / 2) * (3 * r / 2) := by ring
      _ ≤ r * d * (r + d) := by gcongr
  have hterm1 : |(-(‖y‖ ^ 2)) / (r * d * (r + d))| ≤ 1 / 3 * (r ^ 3)⁻¹ := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
    have hy2 : ‖y‖ ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [norm_nonneg y]
    calc ‖y‖ ^ 2 / (r * d * (r + d)) ≤ (1 / 2) ^ 2 / (3 * r ^ 3 / 4) :=
          div_le_div₀ (by positivity) hy2 (by positivity) hden_ge
      _ = 1 / 3 * (r ^ 3)⁻¹ := by field_simp [hr_pos.ne']; ring
  have hterm2 : |inner ℝ x y * ((r - d) * (2 * r + d) / (r ^ 3 * d * (r + d)))| ≤
      7 / 6 * (r ^ 3)⁻¹ := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < r ^ 3 * d * (r + d)),
      abs_of_pos (by positivity : 0 < 2 * r + d)]
    have hin : |inner ℝ x y| ≤ r * (1 / 2) := (abs_real_inner_le_norm x y).trans (by gcongr)
    have hnum_le : |inner ℝ x y| * (|r - d| * (2 * r + d)) ≤
        (r * (1 / 2)) * ((1 / 2) * (7 * r / 2)) := by gcongr; linarith
    have hden5_ge : 3 * r ^ 5 / 4 ≤ r ^ 3 * d * (r + d) := by
      nlinarith [sq_nonneg r, hden_ge]
    calc |inner ℝ x y| * (|r - d| * (2 * r + d) / (r ^ 3 * d * (r + d)))
        = |inner ℝ x y| * (|r - d| * (2 * r + d)) / (r ^ 3 * d * (r + d)) := by ring
      _ ≤ (r * (1 / 2)) * ((1 / 2) * (7 * r / 2)) / (3 * r ^ 5 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden5_ge
      _ = 7 / 6 * (r ^ 3)⁻¹ := by field_simp [hr_pos.ne']; ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (by ring_nf; rfl))

private lemma integrableOn_compl_ball_inv_norm_cube :
    MeasureTheory.IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 3)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ MeasureTheory.volume := by
  refine ⟨(continuous_norm.pow 3).measurable.inv.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
  let F : EuclideanSpace ℝ (Fin 2) → ENNReal :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ.indicator fun x ↦ ENNReal.ofReal (‖x‖ ^ 3)⁻¹
  have hset : (∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
      ‖(‖x‖ ^ 3)⁻¹‖ₑ) = ∫⁻ x, F x := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_ball.compl]
    refine MeasureTheory.lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ
    · simp [F, hx, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))]
    · simp [F, hx]
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * F (MeasureTheory.planarEuclideanEquiv (polarCoord.symm p))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((((continuous_norm.pow 3).measurable.inv.ennreal_ofReal).indicator
        measurableSet_ball.compl).comp
        (MeasureTheory.planarEuclideanEquiv.continuous.measurable.comp
          (continuous_fst.mul (Real.continuous_cos.comp continuous_snd) |>.prodMk
            (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).measurable))
  rw [hset, ← MeasureTheory.measurePreserving_planarEuclideanEquiv.lintegral_comp_emb
    MeasureTheory.planarEuclideanEquiv.toHomeomorph.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm, polarCoord_target, MeasureTheory.Measure.volume_eq_prod]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.setLIntegral_prod _ hF_meas.aemeasurable]
  have hIoi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
  have hIoi_fin : (∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ))) < ⊤ := by
    have hcongr : (∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ))) =
        ∫⁻ r in Set.Ioi (1 : ℝ), ‖r ^ (-2 : ℝ)‖ₑ :=
      MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hr).le _)]
    exact hcongr ▸ MeasureTheory.hasFiniteIntegral_iff_eNorm.mp hIoi.hasFiniteIntegral
  have hle : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ α in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * F (MeasureTheory.planarEuclideanEquiv (polarCoord.symm (r, α)))) ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ)) := by
    rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop),
      ← MeasureTheory.lintegral_indicator measurableSet_Ioi,
      ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 : ℝ))]
      with r hr1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hr1
    by_cases hr0 : 0 < r
    · rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · have hzero : ∀ α : ℝ,
            F (MeasureTheory.planarEuclideanEquiv (polarCoord.symm (r, α))) = 0 := fun α ↦ by
          have hnot : r • rayUnitNormal α ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
              norm_rayUnitNormal, hlt]
          rw [planarEuclideanEquiv_polarCoord_symm]; simp [F, hnot]
        rw [Set.indicator_of_mem hr0, Set.indicator_of_notMem hlt.not_gt]
        simp_rw [hzero]; simp
      · rw [Set.indicator_of_mem hr0, Set.indicator_of_mem hgt]
        have hval : ∀ α : ℝ,
            ENNReal.ofReal r * F (MeasureTheory.planarEuclideanEquiv (polarCoord.symm (r, α))) =
              ENNReal.ofReal (r ^ (-2 : ℝ)) := fun α ↦ by
          have hmem : r • rayUnitNormal α ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
              norm_rayUnitNormal, hgt.le]
          rw [planarEuclideanEquiv_polarCoord_symm]
          simp only [F, Set.indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg hr0.le,
            norm_rayUnitNormal, mul_one, ← ENNReal.ofReal_mul hr0.le]
          congr 1; rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          field_simp [hr0.ne']
        simp_rw [hval]
        rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo,
          show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
    · simp [hr0, show ¬ (1 < r) by linarith]
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIoi_fin)

/-- **Counterexample to the $\frac{1}{2\pi}$ Radon backprojection prefactor**: there exists a
smooth nonzero tensor field $\mathbf{f} \in
C_0^\infty(\mathbb{D}_{R \sin \theta}; S^2(\mathbb{R}^2))$ ($R = 2$, $\theta = \pi / 6$) whose
scalar component $g(x) = f_{11}(x)$ satisfies $(-\Delta)^{-1/2} g \in L^1(\mathbb{R}^2)$, so that
the repaired inversion formula with $\frac{1}{4\pi}$ recovers $\mathbf{f}$ exactly while the
$\frac{1}{2\pi}$ formula evaluates to $2 g(0) \neq g(0)$. -/
theorem exists_smoothCompact_radon_two_pi_inv_factor_ne :
    ∃ (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f ∧
      f 0 ≠ 0 ∧
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (f x).comp ![0, 0]
      MeasureTheory.Integrable (invSqrtLaplacian g) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / (4 * Real.pi)) * sqrtLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) x = g x) ∧
      (1 / (2 * Real.pi)) * sqrtLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) 0 ≠ g 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let b₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ b y + b (-y)
  have hb₀_even : ∀ y, b₀ (-y) = b₀ y := fun y ↦ by dsimp [b₀]; rw [neg_neg, add_comm]
  have hb₀_cd : ContDiff ℝ ∞ b₀ := b.contDiff.add (b.contDiff.comp contDiff_neg)
  have hb₀_zero_of : ∀ y : EuclideanSpace ℝ (Fin 2), 1 / 4 ≤ ‖y‖ → b₀ y = 0 := fun y hy ↦ by
    have hrOut : b.rOut = 1 / 4 := rfl
    have h1 : b y = 0 := b.zero_of_le_dist (by simpa [dist_zero_right, hrOut] using hy)
    have h2 : b (-y) = 0 := b.zero_of_le_dist (by simpa [dist_zero_right, norm_neg, hrOut] using hy)
    simp [b₀, h1, h2]
  have hb₀_supp : HasCompactSupport b₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) fun y hy ↦ by
      by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact Function.mem_support.mp hy (hb₀_zero_of y hnot.le)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ b₀ y - (1 / 4 : ℝ) * b₀ ((1 / 2 : ℝ) • y)
  have hg_cd : ContDiff ℝ ∞ g :=
    hb₀_cd.sub (contDiff_const.mul (hb₀_cd.comp (contDiff_id.const_smul (1 / 2 : ℝ))))
  have hg_even : ∀ y, g (-y) = g y := fun y ↦ by simp only [g, smul_neg, hb₀_even]
  have hg_zero_of : ∀ y : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖y‖ → g y = 0 := fun y hy ↦ by
    have h1 : b₀ y = 0 := hb₀_zero_of y (by linarith)
    have h2 : b₀ ((1 / 2 : ℝ) • y) = 0 :=
      hb₀_zero_of _ (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith)
    dsimp only [g]; rw [h1, h2, mul_zero, sub_zero]
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) fun y hy ↦ by
      by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact Function.mem_support.mp hy (hg_zero_of y hnot.le)
  have hg_disk : IsSmoothCompactInDisk 1 g := ⟨hg_cd, hg_supp,
    Set.Subset.trans (closure_minimal (fun y hy ↦ by
      by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact Function.mem_support.mp hy (hg_zero_of y hnot.le)) Metric.isClosed_closedBall)
      (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))⟩
  have hg_zero_val : g 0 = 3 / 2 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [g, b₀, hb0]; norm_num
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_cd.continuous.integrable_of_hasCompactSupport hg_supp
  have hb₀_int : MeasureTheory.Integrable b₀ MeasureTheory.volume :=
    hb₀_cd.continuous.integrable_of_hasCompactSupport hb₀_supp
  have hb₀_dil_int : MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * b₀ ((1 / 2 : ℝ) • y)) :=
    ((hb₀_cd.comp (contDiff_id.const_smul (1 / 2 : ℝ))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) fun y hy ↦ by
        by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        exact Function.mem_support.mp hy (hb₀_zero_of _ (by
          change 1 / 4 ≤ ‖(1 / 2 : ℝ) • y‖
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith)))).const_mul (1 / 4)
  have hg_integral_zero : (∫ y : EuclideanSpace ℝ (Fin 2), g y) = 0 := by
    change (∫ y : EuclideanSpace ℝ (Fin 2), b₀ y - (1 / 4 : ℝ) * b₀ ((1 / 2 : ℝ) • y)) = 0
    rw [MeasureTheory.integral_sub hb₀_int hb₀_dil_int, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul, finrank_euclideanSpace, Fintype.card_fin,
      smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < ((1 / 2 : ℝ) ^ 2)⁻¹)]; ring
  have hg_moment_zero : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * g y) = 0 := fun x ↦ by
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ inner ℝ x y * g y
    have heq : (∫ y, h y) = -∫ y, h y := by
      calc (∫ y, h y) = ∫ y, h (-y) := (MeasureTheory.integral_neg_eq_self h _).symm
        _ = ∫ y, -h y := MeasureTheory.integral_congr_ae (.of_forall fun y ↦ by
            dsimp [h]; rw [inner_neg_right, hg_even]; ring)
        _ = -∫ y, h y := MeasureTheory.integral_neg _
    linarith
  have hinv_cont : Continuous (invSqrtLaplacian g) :=
    Complex.continuous_re.comp
      (integrable_invSqrtSymbol_of_contDiff_compact hg_cd hg_supp).continuous_fourierInv
  have hinv_int : MeasureTheory.Integrable (invSqrtLaplacian g) := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self (Metric.ball 0 1),
      MeasureTheory.integrableOn_union]
    refine ⟨(hinv_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall, ?_⟩
    let C : ℝ := (3 / (4 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2), |g y|
    refine (integrableOn_compl_ball_inv_norm_cube.const_mul C).mono'
      hinv_cont.aestronglyMeasurable.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball.compl fun x hx ↦ ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hker_int : MeasureTheory.Integrable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖⁻¹ * |g y|) := by
      refine (hg_int.abs.const_mul 2).mono'
        (((continuous_const.sub continuous_id).norm.measurable.inv.mul
          hg_cd.continuous.abs.measurable).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (abs_nonneg _))]
      by_cases hy : ‖y‖ ≤ 1 / 2
      · have hd : 1 / 2 ≤ ‖x - y‖ := by have htri := norm_sub_norm_le x y; linarith
        exact mul_le_mul_of_nonneg_right
          ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)) (abs_nonneg _)
      · push Not at hy; rw [hg_zero_of y hy.le, abs_zero, mul_zero, mul_zero]
    have hint1 : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖⁻¹ * g y) :=
      hker_int.mono' (((continuous_const.sub continuous_id).norm.measurable.inv.mul
        hg_cd.continuous.measurable).aestronglyMeasurable) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))])
    have hint3 : MeasureTheory.Integrable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y) :=
      ((continuous_const.mul (continuous_const.inner continuous_id)).mul
        hg_cd.continuous).integrable_of_hasCompactSupport hg_supp.mul_left
    have hsub_int : (∫ y : EuclideanSpace ℝ (Fin 2), ‖x - y‖⁻¹ * g y) =
        ∫ y : EuclideanSpace ℝ (Fin 2),
          (‖x - y‖⁻¹ - ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y := by
      have hsplit : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (‖x - y‖⁻¹ - ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y) =
          fun y ↦ (‖x - y‖⁻¹ * g y - ‖x‖⁻¹ * g y) - ((‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y := by
        ext y; ring
      have hint12 : MeasureTheory.Integrable
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖⁻¹ * g y - ‖x‖⁻¹ * g y) :=
        hint1.sub (hg_int.const_mul _)
      rw [hsplit, MeasureTheory.integral_sub hint12 hint3,
        MeasureTheory.integral_sub hint1 (hg_int.const_mul _),
        MeasureTheory.integral_const_mul, hg_integral_zero, mul_zero, sub_zero]
      simp_rw [mul_assoc, MeasureTheory.integral_const_mul, hg_moment_zero, mul_zero, sub_zero]
    have hnorm_eq : invSqrtLaplacian g x =
        (1 / (2 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2),
          (‖x - y‖⁻¹ - ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y := by
      have h4 :=
        (integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian hg_cd hg_supp x).symm.trans
          (integral_scalarRadonTransform_eq_two_mul_riesz_integral hg_cd hg_supp x)
      rw [hsub_int] at h4; have hpi : 4 * Real.pi ≠ 0 := by positivity
      field_simp [hpi] at h4 ⊢; linarith
    rw [Real.norm_eq_abs, hnorm_eq, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hle_abs : |∫ y : EuclideanSpace ℝ (Fin 2),
        (‖x - y‖⁻¹ - ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y| ≤
        ((3 / 2 : ℝ) * (‖x‖ ^ 3)⁻¹) * ∫ y : EuclideanSpace ℝ (Fin 2), |g y| := by
      rw [← Real.norm_eq_abs, ← MeasureTheory.integral_const_mul]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hg_int.abs.const_mul _) (.of_forall fun y ↦ ?_))
      dsimp only; rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : ‖y‖ ≤ 1 / 2
      · exact mul_le_mul_of_nonneg_right (inv_norm_sub_bound hx1 hy) (abs_nonneg _)
      · push Not at hy; rw [hg_zero_of y hy.le, abs_zero, mul_zero, mul_zero]
    calc 1 / (2 * Real.pi) * |∫ y : EuclideanSpace ℝ (Fin 2),
            (‖x - y‖⁻¹ - ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * inner ℝ x y) * g y|
        ≤ 1 / (2 * Real.pi) * (((3 / 2 : ℝ) * (‖x‖ ^ 3)⁻¹) *
            ∫ y : EuclideanSpace ℝ (Fin 2), |g y|) := by gcongr
      _ = C * (‖x‖ ^ 3)⁻¹ := by dsimp [C]; ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let T₀ : SymmetricTensor 2 := SymmetricTensor.symPow e₀ 2
  have he₀ : ∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ u = u 0 := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have hT₀00 : T₀.comp ![0, 0] = 1 := by
    rw [SymmetricTensor.comp_apply, SymmetricTensor.symPow_apply]
    simp [he₀, e₀, EuclideanSpace.single]
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 := fun x ↦ g x • T₀
  have hf_disk : IsSmoothCompactInDisk (2 * Real.sin (Real.pi / 6)) f := by
    rw [show (2 : ℝ) * Real.sin (Real.pi / 6) = 1 by rw [Real.sin_pi_div_six]; norm_num]
    exact isSmoothCompactInDisk_smul_const hg_disk T₀
  have hf0_ne : f 0 ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun T : SymmetricTensor 2 ↦ T.comp ![0, 0]) h0
    change (g 0 • T₀).comp ![0, 0] = (0 : SymmetricTensor 2).comp ![0, 0] at hcomp
    rw [SymmetricTensor.comp_smul, hT₀00, mul_one, hg_zero_val, SymmetricTensor.comp_zero] at hcomp
    norm_num at hcomp
  have hfg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (f x).comp ![0, 0]) = g := by
    ext x; change (g x • T₀).comp ![0, 0] = g x; rw [SymmetricTensor.comp_smul, hT₀00, mul_one]
  refine ⟨2, Real.pi / 6, f, by norm_num, by positivity, by linarith [Real.pi_pos], hf_disk,
    hf0_ne, ?_⟩
  dsimp only
  have hfg_pt : ∀ x : EuclideanSpace ℝ (Fin 2), (f x).comp ![0, 0] = g x := congrFun hfg
  have hrec := sqrtLaplacian_integral_scalarRadonTransform_eq hg_cd hg_supp hinv_int
  refine ⟨hfg ▸ hinv_int, fun x ↦ by simpa only [hfg_pt] using hrec x, ?_⟩
  have h0 := hrec 0
  set S : ℝ := sqrtLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
    ∫ α in (0 : ℝ)..(2 * Real.pi), scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) 0
  have hS : (1 / (2 * Real.pi)) * S = 2 * g 0 := by
    calc (1 / (2 * Real.pi)) * S = 2 * ((1 / (4 * Real.pi)) * S) := by ring
      _ = 2 * g 0 := by rw [h0]
  have hrad_congr : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        scalarRadonTransform (fun x ↦ (f x).comp ![0, 0]) α (inner ℝ y (rayUnitNormal α))) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          scalarRadonTransform g α (inner ℝ y (rayUnitNormal α)) := by simp_rw [hfg]
  change (1 / (2 * Real.pi)) * sqrtLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        scalarRadonTransform (fun x ↦ (f x).comp ![0, 0]) α
          (inner ℝ y (rayUnitNormal α))) 0 ≠ (f 0).comp ![0, 0]
  rw [hrad_congr, hfg_pt 0]; change (1 / (2 * Real.pi)) * S ≠ g 0; rw [hS, hg_zero_val]; norm_num

/-- Selector choosing the appropriate V-line transform channel (`L`, `T`, or `M k`) at index
`k ≤ m`. -/
noncomputable def vlineDataAt (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) (m k : ℕ) :
    ℝ → ℝ → ℝ :=
  if k = 0 then L else if k = m then T else M k

lemma vlineDataAt_def (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) (m k : ℕ) :
    vlineDataAt L T M m k = if k = 0 then L else if k = m then T else M k := rfl

@[simp, grind =]
theorem vlineDataAt_apply (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) (m k : ℕ) (φ d : ℝ) :
    vlineDataAt L T M m k φ d =
      (if k = 0 then L else if k = m then T else M k) φ d := rfl

private lemma vlineDataAt_eq {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m)
    {L T : ℝ → ℝ → ℝ} {M : ℕ → ℝ → ℝ → ℝ}
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      L φ d = longitudinalVLineTransform R θ f φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      T φ d = transverseVLineTransform R θ f φ d)
    (hM : ∀ k, 1 ≤ k → k ≤ m - 1 →
      ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
        M k φ d = mixedVLineTransform R θ k f φ d)
    {k : ℕ} (hk : k ≤ m)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (2 * Real.pi))
    {d : ℝ} (hd : d ∈ Set.Icc 0 (2 * R)) :
    vlineDataAt L T M m k φ d = mixedVLineTransform R θ k f φ d := by
  rw [vlineDataAt]
  split_ifs with h0 hm
  · subst h0; exact (hL φ hφ d hd).trans (longitudinalVLineTransform_apply R θ f φ d)
  · subst hm; exact (hT φ hφ d hd).trans (transverseVLineTransform_apply R θ f φ d)
  · have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
    have h2 : k ≤ m - 1 := Nat.le_sub_one_of_lt (lt_of_le_of_ne hk hm)
    exact hM k h1 h2 φ hφ d hd

/-- Explicit reconstruction of the $k$-th mixed ray transform $\mathcal{K}^{(k)}\mathbf{f}(\psi, p)$
from the full-data V-line transforms `(L, T, M)` restricted to $[0, 2\pi) \times [0, 2R]$. -/
noncomputable def reconstructMixedRay (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (ψ p : ℝ) : ℝ :=
  if |p| < R * Real.sin θ then
    let φ : ℝ := ψ - θ - Real.pi / 2
    let d : ℝ := R + p / Real.sin θ
    (-1 : ℝ) ^ k * (vlineDataAt L T M m k (wrapAngle φ) d +
      (-1 : ℝ) ^ m * vlineDataAt L T M m k (wrapAngle (φ + Real.pi)) (2 * R - d) -
      vlineDataAt L T M m k (wrapAngle φ) (2 * R))
  else 0

lemma reconstructMixedRay_def (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) (k : ℕ) :
    reconstructMixedRay R θ m L T M k = fun ψ p : ℝ ↦
      if |p| < R * Real.sin θ then
        let φ : ℝ := ψ - θ - Real.pi / 2
        let d : ℝ := R + p / Real.sin θ
        (-1 : ℝ) ^ k * (vlineDataAt L T M m k (wrapAngle φ) d +
          (-1 : ℝ) ^ m * vlineDataAt L T M m k (wrapAngle (φ + Real.pi)) (2 * R - d) -
          vlineDataAt L T M m k (wrapAngle φ) (2 * R))
      else 0 := rfl

@[simp, grind =]
theorem reconstructMixedRay_apply (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (ψ p : ℝ) :
    reconstructMixedRay R θ m L T M k ψ p =
      if |p| < R * Real.sin θ then
        let φ : ℝ := ψ - θ - Real.pi / 2
        let d : ℝ := R + p / Real.sin θ
        (-1 : ℝ) ^ k * (vlineDataAt L T M m k (wrapAngle φ) d +
          (-1 : ℝ) ^ m * vlineDataAt L T M m k (wrapAngle (φ + Real.pi)) (2 * R - d) -
          vlineDataAt L T M m k (wrapAngle φ) (2 * R))
      else 0 := rfl

theorem reconstructMixedRay_eq {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf : IsSmoothCompactInDisk (R * Real.sin θ) f)
    {L T : ℝ → ℝ → ℝ} {M : ℕ → ℝ → ℝ → ℝ}
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      L φ d = longitudinalVLineTransform R θ f φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      T φ d = transverseVLineTransform R θ f φ d)
    (hM : ∀ k, 1 ≤ k → k ≤ m - 1 →
      ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
        M k φ d = mixedVLineTransform R θ k f φ d)
    {k : ℕ} (hk : k ≤ m) (ψ p : ℝ) :
    reconstructMixedRay R θ m L T M k ψ p = mixedRayTransform k f ψ p := by
  rw [reconstructMixedRay_apply]
  split_ifs with hp
  · have hdisk : IsSmoothCompactInDisk R f :=
      isSmoothCompactInDisk_mono (mul_le_of_le_one_right hR.le (Real.sin_le_one θ)) hf
    let φ : ℝ := ψ - θ - Real.pi / 2
    let d : ℝ := R + p / Real.sin θ
    have hd_oo : d ∈ Set.Ioo 0 (2 * R) := add_div_sin_mem_Ioo hθ₀ hθ₁ hp
    have hwrap : ∀ α d', d' ∈ Set.Icc 0 (2 * R) →
        vlineDataAt L T M m k (wrapAngle α) d' = mixedVLineTransform R θ k f α d' :=
      fun α d' hd' ↦ by
        rw [vlineDataAt_eq R θ f hL hT hM hk (wrapAngle_mem_Ico α) hd',
          mixedVLineTransform_wrapAngle]
    dsimp only
    rw [hwrap φ d (Set.Ioo_subset_Icc_self hd_oo),
      hwrap (φ + Real.pi) (2 * R - d) ⟨by linarith [hd_oo.2], by linarith [hd_oo.1]⟩,
      hwrap φ (2 * R) ⟨by linarith, le_rfl⟩]
    have hscat := mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d hk hdisk
    rw [scatterAngle_sub_eq, scatterOffset_add_div_eq hθ₀ hθ₁] at hscat
    exact hscat.symm
  · push Not at hp; exact (mixedRayTransform_eq_zero_of_abs_ge k hf ψ hp).symm

/-- Explicit full-data inversion operator reconstructing a symmetric $m$-tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_{R \sin \theta}; S^m(\mathbb{R}^2))$ from its
longitudinal, transverse, and mixed V-line transforms `(L, T, M)` on
$[0, 2\pi) \times [0, 2R]$. -/
noncomputable def reconstructTensorFromVLine (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : SymmetricTensor m :=
  assembleSymmetricTensor m fun k ↦
    reconstructFromScalarRadon
      (fun ψ p ↦ ∑ j : Fin (m + 1),
        tensorMatrixA m ψ k j * reconstructMixedRay R θ m L T M j ψ p)
      x

lemma reconstructTensorFromVLine_def (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) :
    reconstructTensorFromVLine R θ m L T M = fun x : EuclideanSpace ℝ (Fin 2) ↦
      assembleSymmetricTensor m fun k ↦
        reconstructFromScalarRadon
          (fun ψ p ↦ ∑ j : Fin (m + 1),
            tensorMatrixA m ψ k j * reconstructMixedRay R θ m L T M j ψ p)
          x := rfl

@[simp, grind =]
theorem reconstructTensorFromVLine_apply (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructTensorFromVLine R θ m L T M x =
      assembleSymmetricTensor m fun k ↦
        reconstructFromScalarRadon
          (fun ψ p ↦ ∑ j : Fin (m + 1),
            tensorMatrixA m ψ k j * reconstructMixedRay R θ m L T M j ψ p)
          x := rfl

/-- **Full-data explicit V-line tensor inversion**: any smooth symmetric $m$-tensor field
$\mathbf{f}$ compactly supported in $\mathbb{D}_{R \sin \theta}$ is explicitly recovered at every
$x \in \mathbb{R}^2$ by `reconstructTensorFromVLine` from its longitudinal, transverse, and mixed
V-line transforms on $[0, 2\pi) \times [0, 2R]$. -/
theorem full_data_recovery_explicit {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf : IsSmoothCompactInDisk (R * Real.sin θ) f)
    {L T : ℝ → ℝ → ℝ} {M : ℕ → ℝ → ℝ → ℝ}
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      L φ d = longitudinalVLineTransform R θ f φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      T φ d = transverseVLineTransform R θ f φ d)
    (hM : ∀ k, 1 ≤ k → k ≤ m - 1 →
      ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
        M k φ d = mixedVLineTransform R θ k f φ d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructTensorFromVLine R θ m L T M x = f x := by
  rw [reconstructTensorFromVLine_apply]
  have hcomp : (fun k : Fin (m + 1) ↦
      reconstructFromScalarRadon
        (fun ψ p ↦ ∑ j : Fin (m + 1),
          tensorMatrixA m ψ k j * reconstructMixedRay R θ m L T M j ψ p) x) =
      fun k : Fin (m + 1) ↦ (f x).comp (stdMultiIdx m k) := by
    ext k
    have hrad : (fun ψ p : ℝ ↦ ∑ j : Fin (m + 1),
        tensorMatrixA m ψ k j * reconstructMixedRay R θ m L T M j ψ p) =
        scalarRadonTransform (fun y ↦ (f y).comp (stdMultiIdx m k)) := by
      ext ψ p
      simp_rw [fun j : Fin (m + 1) ↦
        reconstructMixedRay_eq hR hθ₀ hθ₁ hf hL hT hM (Nat.lt_succ_iff.mp j.isLt) ψ p]
      exact (scalarRadonTransform_comp_eq_sum_tensorMatrixA hf.1.continuous hf.2.1 k ψ p).symm
    rw [hrad]
    have hcomp_disk := isSmoothCompactInDisk_comp hf
      ({ toFun := fun T : SymmetricTensor m ↦ T.comp (stdMultiIdx m k)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         cont := continuous_comp_clm (stdMultiIdx m k) } : SymmetricTensor m →L[ℝ] ℝ)
    exact reconstructFromScalarRadon_eq hcomp_disk.1 hcomp_disk.2.1 x
  rw [hcomp]; exact assembleSymmetricTensor_eq_of_comp (f x)

/-- **Full-data uniqueness theorem**: two smooth symmetric $m$-tensor fields supported in
$\mathbb{D}_{R \sin \theta}$ whose longitudinal, transverse, and mixed V-line transforms agree on
$[0, 2\pi) \times [0, 2R]$ are equal everywhere on $\mathbb{R}^2$. -/
theorem full_data_recovery_unique {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf₁ : IsSmoothCompactInDisk (R * Real.sin θ) f₁)
    (hf₂ : IsSmoothCompactInDisk (R * Real.sin θ) f₂)
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      longitudinalVLineTransform R θ f₁ φ d = longitudinalVLineTransform R θ f₂ φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      transverseVLineTransform R θ f₁ φ d = transverseVLineTransform R θ f₂ φ d)
    (hM : ∀ k, 1 ≤ k → k ≤ m - 1 →
      ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
        mixedVLineTransform R θ k f₁ φ d = mixedVLineTransform R θ k f₂ φ d) :
    f₁ = f₂ := by
  funext x
  exact (full_data_recovery_explicit hR hθ₀ hθ₁ hf₁
    (fun φ hφ d hd ↦ (hL φ hφ d hd).symm) (fun φ hφ d hd ↦ (hT φ hφ d hd).symm)
    (fun k hk1 hk2 φ hφ d hd ↦ (hM k hk1 hk2 φ hφ d hd).symm) x).symm.trans
    (full_data_recovery_explicit hR hθ₀ hθ₁ hf₂
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl) x)

/-- Kernel triviality: any smooth symmetric $m$-tensor field supported in
$\mathbb{D}_{R \sin \theta}$ whose longitudinal, transverse, and mixed V-line transforms vanish on
$[0, 2\pi) \times [0, 2R]$ is identically zero. -/
theorem eq_zero_of_vlineTransform_eq_zero {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf : IsSmoothCompactInDisk (R * Real.sin θ) f)
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      longitudinalVLineTransform R θ f φ d = 0)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      transverseVLineTransform R θ f φ d = 0)
    (hM : ∀ k, 1 ≤ k → k ≤ m - 1 →
      ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
        mixedVLineTransform R θ k f φ d = 0) :
    f = 0 := by
  refine full_data_recovery_unique hR hθ₀ hθ₁ hf ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    (fun φ hφ d hd ↦ by rw [hL φ hφ d hd]; simp [longitudinalVLineTransform_eq_integral])
    (fun φ hφ d hd ↦ by rw [hT φ hφ d hd]; simp [transverseVLineTransform_eq_integral])
    (fun k hk1 hk2 φ hφ d hd ↦ by rw [hM k hk1 hk2 φ hφ d hd]; simp [mixedVLineTransform_eq_eval])

/-- Non-vacuity witness for full-data V-line tensor tomography: there exists a nonzero smooth
anisotropic symmetric $2$-tensor field compactly supported in $\mathbb{D}_{R \sin \theta}$ for
$R = 2$ and $\theta = \pi / 6$ that is explicitly reconstructed by `reconstructTensorFromVLine`. -/
theorem exists_full_data_recovery_witness :
    ∃ (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f ∧
      f 0 ≠ 0 ∧
      reconstructTensorFromVLine R θ 2
        (longitudinalVLineTransform R θ f)
        (transverseVLineTransform R θ f)
        (fun k ↦ mixedVLineTransform R θ k f) = f := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let T₀ : SymmetricTensor 2 := (2 : ℝ) • SymmetricTensor.symPow e₀ 2 +
    (2 : ℝ) • SymmetricTensor.mixedSymProd e₀ e₁ 2 1 + (3 : ℝ) • SymmetricTensor.symPow e₁ 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hc00 : T₀.comp ![0, 0] = 2 := by
    simp only [T₀, SymmetricTensor.comp_apply, SymmetricTensor.add_apply,
      SymmetricTensor.smul_apply, SymmetricTensor.symPow_apply, SymmetricTensor.mixedSymProd_apply,
      huniv, Finset.sum_pair hne_swap, Fin.prod_univ_two, mixedDirVec_apply]
    simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_disk : IsSmoothCompactInDisk 1 (b : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ Metric.closedBall_subset_ball (by norm_num)⟩
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 := fun x ↦ b x • T₀
  have hf_disk : IsSmoothCompactInDisk (2 * Real.sin (Real.pi / 6)) f := by
    rw [show (2 : ℝ) * Real.sin (Real.pi / 6) = 1 by rw [Real.sin_pi_div_six]; norm_num]
    exact isSmoothCompactInDisk_smul_const hb_disk T₀
  have hf0_ne : f 0 ≠ 0 := by
    intro h0
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have hcomp := congrArg (fun T : SymmetricTensor 2 ↦ T.comp ![0, 0]) h0
    change (b 0 • T₀).comp ![0, 0] = (0 : SymmetricTensor 2).comp ![0, 0] at hcomp
    rw [SymmetricTensor.comp_smul, hb0, one_mul, hc00, SymmetricTensor.comp_zero] at hcomp
    norm_num at hcomp
  refine ⟨2, Real.pi / 6, f, by norm_num, by positivity, by linarith [Real.pi_pos], hf_disk,
    hf0_ne, funext fun x ↦ full_data_recovery_explicit (by norm_num) (by positivity)
      (by linarith [Real.pi_pos]) hf_disk (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ _ _ ↦ rfl) x⟩

end PlanarRadonAndFullRecovery

end Papers.arxiv_2502_05128
