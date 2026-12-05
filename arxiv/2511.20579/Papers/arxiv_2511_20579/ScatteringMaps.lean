module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Perry, "The modified
   Novikov-Veslov Equation and the Inverse Scattering Transform", arXiv:2511.20579,
   https://arxiv.org/abs/2511.20579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchwartzCauchyIdentities
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts


/-!
# Direct and Inverse Scattering Maps for the DS II / mNV Hierarchy

This module formalizes Section 2 and Lemma 3.1 of Peter A. Perry, *The Modified Novikov-Veselov
Equation and the
Inverse Scattering Transform* (`arXiv:2511.20579v1`):

- The oscillatory phase kernel $e_k(z) = e^{\overline{k}\overline{z} - k z}$, its algebraic
  symmetries, unit modulus, and Wirtinger derivatives in $z$ and $k$.
- The planar Cauchy operators $\overline{\partial}^{-1}$ and $\partial^{-1}$
  (`\eqref{sec:inverse-scattering}`).
- The direct scattering $\overline{\partial}$-problem (`\eqref{DSII.direct}`) and direct scattering
  transform $\mathcal{R}(u)$ (`\eqref{DSII.direct.map}`).
- The linearized direct and inverse Fourier transforms $\mathcal{F}, \mathcal{F}^{-1}$
  (`\eqref{F.direct}`, `\eqref{F.inverse}`) and Fourier differentiation laws
  $\mathcal{F}_k(\partial u) = k \mathcal{F}_k(u)$,
  $\mathcal{F}_k(\overline{\partial} u) = -\overline{k} \mathcal{F}_k(u)$.
- The inverse scattering $\overline{\partial}$-problem (`\eqref{DSII.inverse}`), inverse
  scattering transform $\mathcal{I}(r)$ (`\eqref{DSII.inverse.map}`), dispersion relations
  $\varphi_{\mathrm{DS}}$ (`\eqref{varphi.DS}`) and $\varphi_{\mathrm{mNV}}$ (`\eqref{varphi.mNV}`),
  and IST solution formulas (`\eqref{IST.DS}`, `\eqref{IST.mNV}`).
- Lemma 3.1: sign, parity, and conjugation symmetries of $\mathcal{R}$.
-/

namespace Papers.arxiv_2511_20579

open Complex MeasureTheory Filter Topology
open scoped ContDiff SchwartzMap

public noncomputable section

private theorem wirtingerDeriv_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.wirtingerDeriv g z 1 + g z * TauCeti.wirtingerDeriv f z 1 := by
  change TauCeti.wirtingerDeriv (f * g) z 1 = _
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem conjWirtingerDeriv_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.conjWirtingerDeriv g z 1 + g z * TauCeti.conjWirtingerDeriv f z 1 := by
  change TauCeti.conjWirtingerDeriv (f * g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-! ### Oscillatory Phase Kernel `e_k(z) = exp(conj k * conj z - k * z)` -/

/-- The oscillatory phase kernel $e_k(z) = e^{\overline{k}\overline{z} - k z}$ of
Section 2 of `arXiv:2511.20579v1`. -/
@[expose] def phaseKernel (k z : ℂ) : ℂ :=
  Complex.exp (starRingEnd ℂ k * starRingEnd ℂ z - k * z)

/-- Defining formula for `phaseKernel`. -/
theorem phaseKernel_apply (k z : ℂ) :
    phaseKernel k z = Complex.exp (starRingEnd ℂ k * starRingEnd ℂ z - k * z) :=
  rfl

@[simp]
theorem phaseKernel_zero_left (z : ℂ) : phaseKernel 0 z = 1 := by
  simp [phaseKernel]

@[simp]
theorem phaseKernel_zero_right (k : ℂ) : phaseKernel k 0 = 1 := by
  simp [phaseKernel]

theorem phaseKernel_neg_left (k z : ℂ) : phaseKernel (-k) z = (phaseKernel k z)⁻¹ := by
  simp only [phaseKernel, ← Complex.exp_neg]
  congr 1
  simp only [map_neg]
  ring

theorem phaseKernel_neg_right (k z : ℂ) : phaseKernel k (-z) = (phaseKernel k z)⁻¹ := by
  simp only [phaseKernel, ← Complex.exp_neg]
  congr 1
  simp only [map_neg]
  ring

theorem phaseKernel_neg_neg (k z : ℂ) : phaseKernel (-k) (-z) = phaseKernel k z := by
  simp [phaseKernel]

theorem phaseKernel_add_left (k₁ k₂ z : ℂ) :
    phaseKernel (k₁ + k₂) z = phaseKernel k₁ z * phaseKernel k₂ z := by
  simp only [phaseKernel, ← Complex.exp_add]
  congr 1
  simp only [map_add]
  ring

theorem phaseKernel_add_right (k z₁ z₂ : ℂ) :
    phaseKernel k (z₁ + z₂) = phaseKernel k z₁ * phaseKernel k z₂ := by
  simp only [phaseKernel, ← Complex.exp_add]
  congr 1
  simp only [map_add]
  ring

@[simp]
theorem conj_phaseKernel (k z : ℂ) :
    starRingEnd ℂ (phaseKernel k z) = phaseKernel (-k) z := by
  simp only [phaseKernel, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, starRingEnd_self_apply, map_neg]
  ring

@[simp]
theorem norm_phaseKernel (k z : ℂ) : ‖phaseKernel k z‖ = 1 := by
  simp only [phaseKernel, Complex.norm_exp, sub_re, mul_re, conj_re, conj_im]
  have hre : k.re * z.re - -k.im * -z.im - (k.re * z.re - k.im * z.im) = 0 := by ring
  rw [hre, Real.exp_zero]

theorem contDiff_phaseKernel_right (k : ℂ) : ContDiff ℝ ∞ (phaseKernel k) := by
  have hexp : (fun z : ℂ ↦ starRingEnd ℂ k * starRingEnd ℂ z - k * z) =
      fun z : ℂ ↦
        (starRingEnd ℂ k • Complex.conjCLE.toContinuousLinearMap -
          k • ContinuousLinearMap.id ℝ ℂ) z := by
    funext z
    simp [smul_eq_mul]
  rw [show phaseKernel k = Complex.exp ∘
      (fun z : ℂ ↦ starRingEnd ℂ k * starRingEnd ℂ z - k * z) from rfl, hexp]
  exact Complex.contDiff_exp.comp (ContinuousLinearMap.contDiff _)

theorem contDiff_phaseKernel_left (z : ℂ) : ContDiff ℝ ∞ (fun k : ℂ ↦ phaseKernel k z) := by
  have hexp : (fun k : ℂ ↦ starRingEnd ℂ k * starRingEnd ℂ z - k * z) =
      fun k : ℂ ↦
        (starRingEnd ℂ z • Complex.conjCLE.toContinuousLinearMap -
          z • ContinuousLinearMap.id ℝ ℂ) k := by
    funext k
    simp [smul_eq_mul, mul_comm]
  rw [show (fun k : ℂ ↦ phaseKernel k z) = Complex.exp ∘
      (fun k : ℂ ↦ starRingEnd ℂ k * starRingEnd ℂ z - k * z) from rfl, hexp]
  exact Complex.contDiff_exp.comp (ContinuousLinearMap.contDiff _)

/-- Complex Wirtinger derivative in `z`: `∂_z (e_k(z)) = -k * e_k(z)`. -/
theorem wirtingerDeriv_phaseKernel_right (k z : ℂ) :
    TauCeti.wirtingerDeriv (phaseKernel k) z 1 = -k * phaseKernel k z := by
  let L : ℂ →L[ℝ] ℂ :=
    starRingEnd ℂ k • Complex.conjCLE.toContinuousLinearMap - k • ContinuousLinearMap.id ℝ ℂ
  have hfn : phaseKernel k = Complex.exp ∘ L := by
    funext w
    simp [phaseKernel, L, smul_eq_mul]
  let hfd := ((Complex.hasDerivAt_exp (L z)).hasFDerivAt.restrictScalars ℝ).comp z
    (ContinuousLinearMap.hasFDerivAt L (x := z))
  rw [TauCeti.wirtingerDeriv_apply, hfn, hfd.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    L, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul,
    map_one, mul_one]
  have hexp_eq : Complex.exp (starRingEnd ℂ k * starRingEnd ℂ z - k * z) = phaseKernel k z := rfl
  rw [hexp_eq, Complex.conj_I]
  linear_combination (2 : ℂ)⁻¹ * (starRingEnd ℂ k + k) * phaseKernel k z * Complex.I_mul_I

/-- Conjugate Wirtinger derivative in `z`: `bar∂_z (e_k(z)) = conj k * e_k(z)`. -/
theorem conjWirtingerDeriv_phaseKernel_right (k z : ℂ) :
    TauCeti.conjWirtingerDeriv (phaseKernel k) z 1 = starRingEnd ℂ k * phaseKernel k z := by
  let L : ℂ →L[ℝ] ℂ :=
    starRingEnd ℂ k • Complex.conjCLE.toContinuousLinearMap - k • ContinuousLinearMap.id ℝ ℂ
  have hfn : phaseKernel k = Complex.exp ∘ L := by
    funext w
    simp [phaseKernel, L, smul_eq_mul]
  let hfd := ((Complex.hasDerivAt_exp (L z)).hasFDerivAt.restrictScalars ℝ).comp z
    (ContinuousLinearMap.hasFDerivAt L (x := z))
  rw [TauCeti.conjWirtingerDeriv_apply, hfn, hfd.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    L, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul,
    map_one, mul_one]
  have hexp_eq : Complex.exp (starRingEnd ℂ k * starRingEnd ℂ z - k * z) = phaseKernel k z := rfl
  rw [hexp_eq, Complex.conj_I]
  linear_combination -(2 : ℂ)⁻¹ * (starRingEnd ℂ k + k) * phaseKernel k z * Complex.I_mul_I

/-- Complex Wirtinger derivative in `k`: `∂_k (e_k(z)) = -z * e_k(z)`. -/
theorem wirtingerDeriv_phaseKernel_left (k z : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ phaseKernel w z) k 1 = -z * phaseKernel k z := by
  have hswap : (fun w ↦ phaseKernel w z) = phaseKernel z := by
    funext w
    simp [phaseKernel, mul_comm]
  rw [hswap, wirtingerDeriv_phaseKernel_right]
  simp [phaseKernel, mul_comm]

/-- Conjugate Wirtinger derivative in `k`: `bar∂_k (e_k(z)) = conj z * e_k(z)`. -/
theorem conjWirtingerDeriv_phaseKernel_left (k z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w ↦ phaseKernel w z) k 1 =
      starRingEnd ℂ z * phaseKernel k z := by
  have hswap : (fun w ↦ phaseKernel w z) = phaseKernel z := by
    funext w
    simp [phaseKernel, mul_comm]
  rw [hswap, conjWirtingerDeriv_phaseKernel_right]
  simp [phaseKernel, mul_comm]

/-! ### Planar Inverse Differential Operators `bar∂⁻¹` and `∂⁻¹` -/

/-- The inverse conjugate Wirtinger operator
$(\overline{\partial}^{-1} f)(z) = \frac{1}{\pi}\int_{\mathbb{C}} \frac{f(\zeta)}{z - \zeta}\,dA$
(Section 2 of `arXiv:2511.20579v1`). -/
@[expose] def dbarInv (f : ℂ → ℂ) : ℂ → ℂ :=
  TauCeti.cauchyTransform f

/-- Defining formula for `dbarInv`. -/
theorem dbarInv_apply (f : ℂ → ℂ) (z : ℂ) :
    dbarInv f z = TauCeti.cauchyTransform f z :=
  rfl

/-- The inverse complex Wirtinger operator
$(\partial^{-1} f)(z) = \frac{1}{\pi}\int_{\mathbb{C}}
\frac{f(\zeta)}{\overline{z}-\overline{\zeta}}\,dA$ (Section 2 of `arXiv:2511.20579v1`). -/
@[expose] def dInv (f : ℂ → ℂ) : ℂ → ℂ :=
  Complex.conjCauchyTransform f

/-- Defining formula for `dInv`. -/
theorem dInv_apply (f : ℂ → ℂ) (z : ℂ) :
    dInv f z = Complex.conjCauchyTransform f z :=
  rfl

theorem dbar_dbarInv (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (dbarInv f) z 1 = f z :=
  SchwartzMap.conjWirtingerDeriv_cauchyTransform f z

theorem dbarInv_dbar (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv (SchwartzMap.conjWirtingerDerivCLM ℂ f) z = f z :=
  SchwartzMap.cauchyTransform_conjWirtingerDeriv f z

theorem d_dInv (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    TauCeti.wirtingerDeriv (dInv f) z 1 = f z :=
  SchwartzMap.wirtingerDeriv_conjCauchyTransform f z

theorem dInv_d (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dInv (SchwartzMap.wirtingerDerivCLM ℂ f) z = f z :=
  SchwartzMap.conjCauchyTransform_wirtingerDeriv f z

theorem conj_dbarInv (f : ℂ → ℂ) (z : ℂ) :
    starRingEnd ℂ (dbarInv f z) = dInv (fun w ↦ starRingEnd ℂ (f w)) z :=
  Complex.conj_cauchyTransform f z

theorem conj_dInv (f : ℂ → ℂ) (z : ℂ) :
    starRingEnd ℂ (dInv f z) = dbarInv (fun w ↦ starRingEnd ℂ (f w)) z :=
  Complex.conj_conjCauchyTransform f z

/-- Multiplicative identity
$(\overline{\partial}^{-1} f)(\overline{\partial}^{-1} g) =
\overline{\partial}^{-1}(f\overline{\partial}^{-1} g + g\overline{\partial}^{-1} f)$
used in Section 4.1.1 of `arXiv:2511.20579v1`. -/
theorem dbarInv_mul_dbarInv (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv f z * dbarInv g z =
      dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv g) f +
        SchwartzMap.smulLeftCLM ℂ (dbarInv f) g) z :=
  SchwartzMap.cauchyTransform_mul_cauchyTransform f g z

/-! ### Linearized Direct and Inverse Transforms (`\eqref{F.direct}`, `\eqref{F.inverse}`) -/

/-- The linearized direct scattering transform
$(\mathcal{F} f)(k) = \frac{1}{\pi} \int_{\mathbb{C}} e_k(z) f(z)\,dA(z)$
(`\eqref{F.direct}`). -/
@[expose] noncomputable def directFourier (f : ℂ → ℂ) (k : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, phaseKernel k z * f z

/-- Defining formula for `directFourier`. -/
theorem directFourier_apply (f : ℂ → ℂ) (k : ℂ) :
    directFourier f k = (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, phaseKernel k z * f z :=
  rfl

/-- The linearized inverse scattering transform
$(\mathcal{F}^{-1} g)(z) = \frac{1}{\pi} \int_{\mathbb{C}} e_{-k}(z) g(k)\,dA(k)$
(`\eqref{F.inverse}`). -/
@[expose] noncomputable def inverseFourier (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, phaseKernel (-k) z * g k

/-- Defining formula for `inverseFourier`. -/
theorem inverseFourier_apply (g : ℂ → ℂ) (z : ℂ) :
    inverseFourier g z = (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, phaseKernel (-k) z * g k :=
  rfl

/-- Compact-support radial cutoff integration by parts for `∂_z (e_k(z) * u(z))`. -/
private theorem integral_wirtingerDeriv_phaseKernel_mul_eq_zero (u : 𝓢(ℂ, ℂ)) (k : ℂ) :
    ∫ z : ℂ, TauCeti.wirtingerDeriv (fun w ↦ phaseKernel k w * u w) z 1 = 0 := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨Mφ, hMφ⟩ :=
    (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((φ.contDiff (n := 2)).continuous_fderiv (by norm_num))
  let Cφ : ℝ := |Mφ| + 1
  have hCφ : 0 < Cφ := by positivity
  let f : ℂ → ℂ := fun z ↦ phaseKernel k z * u z
  have hf_cd : ContDiff ℝ 1 f :=
    ((contDiff_phaseKernel_right k).of_le (by simp)).mul ((u.smooth ⊤).of_le (by simp))
  have hbound_dbar : ∀ (R : ℝ), 0 < R → ∀ z : ℂ,
      ‖TauCeti.wirtingerDeriv (fun w : ℂ ↦ (φ (R⁻¹ • w) : ℂ)) z 1‖ ≤ Cφ * R⁻¹ := by
    intro R hR z
    have hfd : ‖fderiv ℝ (fun w : ℂ ↦ (φ (R⁻¹ • w) : ℂ)) z‖ ≤ Cφ * R⁻¹ := by
      change ‖fderiv ℝ ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (⇑φ) ∘
        fun w : ℂ ↦ R⁻¹ • w) z‖ ≤ _
      have h1 : HasFDerivAt ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (⇑φ) ∘ fun w : ℂ ↦ R⁻¹ • w)
          ((Complex.ofRealCLM.toContinuousLinearMap).comp
            ((fderiv ℝ (⇑φ) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ))) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z
          ((((φ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
            (x := R⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R⁻¹))
      rw [h1.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hofR : ‖Complex.ofRealCLM.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      calc ‖Complex.ofRealCLM.toContinuousLinearMap‖ *
            ‖(fderiv ℝ (⇑φ) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
          ≤ 1 * (‖fderiv ℝ (⇑φ) (R⁻¹ • z)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ ℂ‖) :=
            mul_le_mul hofR (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (Cφ * (R⁻¹ * 1)) := by
            gcongr
            · exact (hMφ (R⁻¹ • z)).trans
                ((le_abs_self Mφ).trans (le_add_of_nonneg_right zero_le_one))
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
                ContinuousLinearMap.norm_id]
        _ = Cφ * R⁻¹ := by ring
    calc ‖TauCeti.wirtingerDeriv (fun w : ℂ ↦ (φ (R⁻¹ • w) : ℂ)) z 1‖
        ≤ ‖fderiv ℝ (fun w : ℂ ↦ (φ (R⁻¹ • w) : ℂ)) z‖ * ‖(1 : ℂ)‖ :=
          TauCeti.norm_wirtingerDeriv_apply_le _ _ _
      _ ≤ (Cφ * R⁻¹) * 1 := by
          rw [norm_one]
          exact mul_le_mul_of_nonneg_right hfd zero_le_one
      _ = Cφ * R⁻¹ := mul_one _
  have hseq_zero : ∀ m : ℕ,
      (∫ z : ℂ, (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ) * TauCeti.wirtingerDeriv f z 1) +
        (∫ z : ℂ, TauCeti.wirtingerDeriv (fun w : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • w) : ℂ)) z 1 *
          f z) = 0 := by
    intro m
    set R : ℝ := (m : ℝ) + 1
    have hR : 0 < R := by positivity
    let χ : ℂ → ℂ := fun z ↦ (φ (R⁻¹ • z) : ℂ)
    have hχ_supp : HasCompactSupport χ :=
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left Complex.ofReal_zero
    have hχ_cd : ContDiff ℝ 1 χ :=
      Complex.ofRealCLM.contDiff.comp ((φ.contDiff (n := 1)).comp (contDiff_id.const_smul R⁻¹))
    have hzero_fd : ∫ z : ℂ, fderiv ℝ (χ * f) z = 0 :=
      TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport (hχ_cd.mul hf_cd) hχ_supp.mul_right
    have hzero_w : ∫ z : ℂ, TauCeti.wirtingerDeriv (χ * f) z 1 = 0 := by
      have h1 : (fun z : ℂ ↦ TauCeti.wirtingerDeriv (χ * f) z 1) =
          fun z : ℂ ↦ (2 : ℂ)⁻¹ *
            (fderiv ℝ (χ * f) z 1 - Complex.I * fderiv ℝ (χ * f) z Complex.I) := by
        funext z
        simp [TauCeti.wirtingerDeriv_apply, smul_eq_mul]
      rw [h1]
      have hint_fd : Integrable (fderiv ℝ (χ * f)) volume :=
        (((hχ_cd.mul hf_cd).continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
          (hχ_supp.mul_right.fderiv ℝ)
      have hint1 : Integrable (fun z : ℂ ↦ fderiv ℝ (χ * f) z 1) volume :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hint_fd
      have hintI : Integrable (fun z : ℂ ↦ fderiv ℝ (χ * f) z Complex.I) volume :=
        (ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hint_fd
      have hev1 : (∫ z : ℂ, fderiv ℝ (χ * f) z 1) = 0 := by
        change (∫ z : ℂ, (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) (fderiv ℝ (χ * f) z)) = 0
        rw [(ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integral_comp_comm hint_fd, hzero_fd, map_zero]
      have hevI : (∫ z : ℂ, fderiv ℝ (χ * f) z Complex.I) = 0 := by
        change (∫ z : ℂ, (ContinuousLinearMap.apply ℝ ℂ Complex.I) (fderiv ℝ (χ * f) z)) = 0
        rw [(ContinuousLinearMap.apply ℝ ℂ Complex.I).integral_comp_comm hint_fd,
          hzero_fd, map_zero]
      rw [integral_const_mul, integral_sub hint1 (hintI.const_mul Complex.I), integral_const_mul,
        hev1, hevI]
      simp
    have hprod_eq : (fun z : ℂ ↦ TauCeti.wirtingerDeriv (χ * f) z 1) =
        (fun z : ℂ ↦ χ z * TauCeti.wirtingerDeriv f z 1) +
          (fun z : ℂ ↦ TauCeti.wirtingerDeriv χ z 1 * f z) := by
      funext z
      change TauCeti.wirtingerDeriv (fun w ↦ χ w * f w) z 1 = _
      rw [wirtingerDeriv_mul_apply_one ((hχ_cd.differentiable one_ne_zero).differentiableAt)
        ((hf_cd.differentiable one_ne_zero).differentiableAt), Pi.add_apply]
      ring
    have hc_df : Continuous (fun z : ℂ ↦ TauCeti.wirtingerDeriv f z 1) := by
      have h1 : (fun z : ℂ ↦ TauCeti.wirtingerDeriv f z 1) =
          fun z : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) := by
        funext z; simp [TauCeti.wirtingerDeriv_apply, smul_eq_mul]
      rw [h1]
      exact continuous_const.mul
        (((hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
          (continuous_const.mul ((hf_cd.continuous_fderiv one_ne_zero).clm_apply
            continuous_const)))
    have hint_a : Integrable (fun z : ℂ ↦ χ z * TauCeti.wirtingerDeriv f z 1) volume :=
      (hχ_cd.continuous.mul hc_df).integrable_of_hasCompactSupport hχ_supp.mul_right
    have hint_b : Integrable (fun z : ℂ ↦ TauCeti.wirtingerDeriv χ z 1 * f z) volume := by
      have hc : Continuous (fun z : ℂ ↦ TauCeti.wirtingerDeriv χ z 1) := by
        have h1 : (fun z : ℂ ↦ TauCeti.wirtingerDeriv χ z 1) =
            fun z : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ χ z 1 - Complex.I * fderiv ℝ χ z Complex.I) := by
          funext z; simp [TauCeti.wirtingerDeriv_apply, smul_eq_mul]
        rw [h1]
        exact continuous_const.mul
          (((hχ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
            (continuous_const.mul ((hχ_cd.continuous_fderiv one_ne_zero).clm_apply
              continuous_const)))
      exact (hc.mul hf_cd.continuous).integrable_of_hasCompactSupport
        ((hχ_supp.fderiv ℝ).mono (fun z hz h0 ↦ hz (by
          simp [TauCeti.wirtingerDeriv_apply, h0]))).mul_right
    have hpi : ((fun z : ℂ ↦ χ z * TauCeti.wirtingerDeriv f z 1) +
        (fun z : ℂ ↦ TauCeti.wirtingerDeriv χ z 1 * f z)) =
        fun z : ℂ ↦ χ z * TauCeti.wirtingerDeriv f z 1 +
          TauCeti.wirtingerDeriv χ z 1 * f z := rfl
    rw [hprod_eq, hpi, integral_add hint_a hint_b] at hzero_w
    simpa only [χ] using hzero_w
  have hd_eq : ∀ z : ℂ,
      TauCeti.wirtingerDeriv f z 1 =
        -k * (phaseKernel k z * u z) +
          phaseKernel k z * SchwartzMap.wirtingerDerivCLM ℂ u z := by
    intro z
    have hp_d : DifferentiableAt ℝ (phaseKernel k) z :=
      ((contDiff_phaseKernel_right k).differentiable (by simp)).differentiableAt
    have hu_d : DifferentiableAt ℝ (u : ℂ → ℂ) z :=
      ((u.smooth ⊤).differentiable (by simp)).differentiableAt
    dsimp only [f]
    rw [wirtingerDeriv_mul_apply_one hp_d hu_d, wirtingerDeriv_phaseKernel_right,
      ← SchwartzMap.wirtingerDerivCLM_apply]
    ring
  have hint_df : Integrable (fun z : ℂ ↦ TauCeti.wirtingerDeriv f z 1) volume := by
    have h1 : Integrable (fun z : ℂ ↦
        -k * (phaseKernel k z * u z) +
          phaseKernel k z * SchwartzMap.wirtingerDerivCLM ℂ u z) volume := by
      refine (u.integrable.norm.const_mul ‖k‖).mono' ?_ ?_ |>.add ?_
      · exact continuous_const.aestronglyMeasurable.mul
          ((contDiff_phaseKernel_right k).continuous.aestronglyMeasurable.mul
            u.continuous.aestronglyMeasurable)
      · filter_upwards with z
        rw [norm_mul, norm_neg, norm_mul, norm_phaseKernel, one_mul]
      · refine (SchwartzMap.wirtingerDerivCLM ℂ u).integrable.norm.mono' ?_ ?_
        · exact (contDiff_phaseKernel_right k).continuous.aestronglyMeasurable.mul
            (SchwartzMap.wirtingerDerivCLM ℂ u).continuous.aestronglyMeasurable
        · filter_upwards with z
          rw [norm_mul, norm_phaseKernel, one_mul]
    simpa only [hd_eq] using h1
  have hlim1 : Tendsto (fun m : ℕ ↦
      ∫ z : ℂ, (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ) * TauCeti.wirtingerDeriv f z 1)
      atTop (𝓝 (∫ z : ℂ, TauCeti.wirtingerDeriv f z 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖TauCeti.wirtingerDeriv f z 1‖)
      (fun m ↦ ((Complex.continuous_ofReal.comp
        (φ.continuous.comp (continuous_id.const_smul ((m + 1 : ℝ)⁻¹)))).aestronglyMeasurable).mul
        hint_df.aestronglyMeasurable) hint_df.norm ?_ ?_
    · intro m
      refine Eventually.of_forall fun z ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
    · refine Eventually.of_forall fun z ↦ ?_
      have hev : ∀ᶠ (m : ℕ) in atTop,
          (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ) * TauCeti.wirtingerDeriv f z 1 =
            TauCeti.wirtingerDeriv f z 1 := by
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖z‖)] with (m : ℕ) hm
        have hm0 : (0 : ℝ) < m + 1 := by positivity
        have hnorm : ‖((m + 1 : ℝ)⁻¹) • z‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hm0.le, inv_mul_le_iff₀ hm0]
          have : ‖z‖ ≤ m := Nat.ceil_le.mp hm
          linarith
        rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm),
          Complex.ofReal_one, one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim2 : Tendsto (fun m : ℕ ↦
      ∫ z : ℂ, TauCeti.wirtingerDeriv (fun w : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • w) : ℂ)) z 1 * f z)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero_lim : Tendsto (fun m : ℕ ↦ (Cφ * ∫ z : ℂ, ‖u z‖) * ((m : ℝ) + 1)⁻¹)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [mul_zero] using (tendsto_const_nhds (x := Cφ * ∫ z : ℂ, ‖u z‖)).mul h1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero_lim
    refine Eventually.of_forall fun m ↦ ?_
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [sub_zero]
    calc ‖∫ z : ℂ, TauCeti.wirtingerDeriv
            (fun w : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • w) : ℂ)) z 1 * f z‖
        ≤ ∫ z : ℂ, ‖TauCeti.wirtingerDeriv
            (fun w : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • w) : ℂ)) z 1 * f z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℂ, (Cφ * ((m : ℝ) + 1)⁻¹) * ‖u z‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (u.integrable.norm.const_mul _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only [f]
          rw [norm_mul, norm_mul, norm_phaseKernel, one_mul]
          exact mul_le_mul_of_nonneg_right (hbound_dbar ((m : ℝ) + 1) hm0 z) (norm_nonneg _)
      _ = (Cφ * ∫ z : ℂ, ‖u z‖) * ((m : ℝ) + 1)⁻¹ := by
          rw [integral_const_mul]
          ring
  have hsum_lim : Tendsto (fun m : ℕ ↦
      (∫ z : ℂ, (φ (((m + 1 : ℝ)⁻¹) • z) : ℂ) * TauCeti.wirtingerDeriv f z 1) +
        (∫ z : ℂ, TauCeti.wirtingerDeriv
          (fun w : ℂ ↦ (φ (((m + 1 : ℝ)⁻¹) • w) : ℂ)) z 1 * f z))
      atTop (𝓝 ((∫ z : ℂ, TauCeti.wirtingerDeriv f z 1) + 0)) := hlim1.add hlim2
  simp_rw [hseq_zero, add_zero] at hsum_lim
  exact tendsto_nhds_unique hsum_lim tendsto_const_nhds

/-- On `𝓢(ℂ, ℂ)`, $\mathcal{F}_k(\partial u) = k \mathcal{F}_k(u)$ for
$e_k(z) = e^{\overline{k}\overline{z} - k z}$ (Section 2, p. 3). -/
theorem directFourier_wirtingerDeriv (u : 𝓢(ℂ, ℂ)) (k : ℂ) :
    directFourier (SchwartzMap.wirtingerDerivCLM ℂ u) k = k * directFourier u k := by
  have hint1 : Integrable (fun z : ℂ ↦ -k * (phaseKernel k z * u z)) volume := by
    refine (u.integrable.norm.const_mul ‖k‖).mono' ?_ ?_
    · exact continuous_const.aestronglyMeasurable.mul
        ((contDiff_phaseKernel_right k).continuous.aestronglyMeasurable.mul
          u.continuous.aestronglyMeasurable)
    · filter_upwards with z
      rw [norm_mul, norm_neg, norm_mul, norm_phaseKernel, one_mul]
  have hint2 : Integrable
      (fun z : ℂ ↦ phaseKernel k z * SchwartzMap.wirtingerDerivCLM ℂ u z) volume := by
    refine (SchwartzMap.wirtingerDerivCLM ℂ u).integrable.norm.mono' ?_ ?_
    · exact (contDiff_phaseKernel_right k).continuous.aestronglyMeasurable.mul
        (SchwartzMap.wirtingerDerivCLM ℂ u).continuous.aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, norm_phaseKernel, one_mul]
  have hzero := integral_wirtingerDeriv_phaseKernel_mul_eq_zero u k
  have hd : (fun z : ℂ ↦ TauCeti.wirtingerDeriv (fun w ↦ phaseKernel k w * u w) z 1) =
      fun z : ℂ ↦ -k * (phaseKernel k z * u z) +
        phaseKernel k z * SchwartzMap.wirtingerDerivCLM ℂ u z := by
    funext z
    have hp_d : DifferentiableAt ℝ (phaseKernel k) z :=
      ((contDiff_phaseKernel_right k).differentiable (by simp)).differentiableAt
    have hu_d : DifferentiableAt ℝ (u : ℂ → ℂ) z :=
      ((u.smooth ⊤).differentiable (by simp)).differentiableAt
    rw [wirtingerDeriv_mul_apply_one hp_d hu_d, wirtingerDeriv_phaseKernel_right,
      ← SchwartzMap.wirtingerDerivCLM_apply]
    ring
  rw [hd, integral_add hint1 hint2, integral_const_mul] at hzero
  simp only [directFourier]
  rw [eq_neg_of_add_eq_zero_right hzero]
  ring

/-- First-order conjugation symmetry of the direct Fourier transform
(Lemma 3.1(iii) at first Born order):
$\mathcal{F}_k(\overline{u}) = \overline{\mathcal{F}_{-k}(u)}$. -/
theorem directFourier_conj (u : 𝓢(ℂ, ℂ)) (k : ℂ) :
    directFourier (SchwartzMap.conjSchwartz u) k =
      starRingEnd ℂ (directFourier u (-k)) := by
  simp only [directFourier, SchwartzMap.conjSchwartz_apply, map_mul, map_inv₀,
    Complex.conj_ofReal, ← integral_conj, conj_phaseKernel, neg_neg]

/-- On `𝓢(ℂ, ℂ)`, $\mathcal{F}_k(\overline{\partial} u) = -\overline{k} \mathcal{F}_k(u)$
for $e_k(z) = e^{\overline{k}\overline{z} - k z}$ (Section 2, p. 3). -/
theorem directFourier_conjWirtingerDeriv (u : 𝓢(ℂ, ℂ)) (k : ℂ) :
    directFourier (SchwartzMap.conjWirtingerDerivCLM ℂ u) k =
      -starRingEnd ℂ k * directFourier u k := by
  have hconj_u : directFourier (SchwartzMap.conjSchwartz u) (-k) =
      starRingEnd ℂ (directFourier u k) := by
    rw [directFourier_conj, neg_neg]
  have h1 := directFourier_wirtingerDeriv (SchwartzMap.conjSchwartz u) (-k)
  have h2 := congrArg (starRingEnd ℂ) h1
  have hcomm :
      SchwartzMap.conjSchwartz (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) =
        SchwartzMap.conjWirtingerDerivCLM ℂ u := by
    ext z
    rw [SchwartzMap.conjSchwartz_apply, SchwartzMap.conj_wirtingerDerivCLM_apply,
      SchwartzMap.conjSchwartz_conjSchwartz]
  have h3 : starRingEnd ℂ (directFourier
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) (-k)) =
      directFourier (SchwartzMap.conjWirtingerDerivCLM ℂ u) k := by
    rw [← hcomm]
    simp only [directFourier, SchwartzMap.conjSchwartz_apply, map_mul, map_inv₀,
      Complex.conj_ofReal, ← integral_conj, conj_phaseKernel, neg_neg]
  rw [h3, hconj_u] at h2
  simp only [map_mul, map_neg, starRingEnd_self_apply] at h2
  rw [h2]

/-! ### Direct and Inverse Scattering Problems (`\eqref{DSII.direct}`, `\eqref{DSII.inverse}`) -/

/-- A solution $(\mu_1(\cdot, k), \mu_2(\cdot, k))$ to the direct scattering
$\overline{\partial}$-problem `\eqref{DSII.direct}` at spectral parameter `k : ℂ`
for potential `u : 𝓢(ℂ, ℂ)`. -/
@[expose] def DirectScatteringSolution (u : 𝓢(ℂ, ℂ)) (k : ℂ) (μ₁ μ₂ : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 μ₁ ∧ ContDiff ℝ 1 μ₂ ∧
    (∀ z : ℂ, TauCeti.conjWirtingerDeriv μ₁ z 1 =
      (2 : ℂ)⁻¹ * phaseKernel k z * u z * starRingEnd ℂ (μ₂ z)) ∧
    (∀ z : ℂ, TauCeti.conjWirtingerDeriv μ₂ z 1 =
      (2 : ℂ)⁻¹ * phaseKernel k z * u z * starRingEnd ℂ (μ₁ z)) ∧
    Tendsto (fun z : ℂ ↦ μ₁ z - 1) (cocompact ℂ) (𝓝 0) ∧
    Tendsto μ₂ (cocompact ℂ) (𝓝 0)

/-- Characterization lemma for `DirectScatteringSolution`. -/
theorem directScatteringSolution_iff (u : 𝓢(ℂ, ℂ)) (k : ℂ) (μ₁ μ₂ : ℂ → ℂ) :
    DirectScatteringSolution u k μ₁ μ₂ ↔
      ContDiff ℝ 1 μ₁ ∧ ContDiff ℝ 1 μ₂ ∧
        (∀ z : ℂ, TauCeti.conjWirtingerDeriv μ₁ z 1 =
          (2 : ℂ)⁻¹ * phaseKernel k z * u z * starRingEnd ℂ (μ₂ z)) ∧
        (∀ z : ℂ, TauCeti.conjWirtingerDeriv μ₂ z 1 =
          (2 : ℂ)⁻¹ * phaseKernel k z * u z * starRingEnd ℂ (μ₁ z)) ∧
        Tendsto (fun z : ℂ ↦ μ₁ z - 1) (cocompact ℂ) (𝓝 0) ∧
        Tendsto μ₂ (cocompact ℂ) (𝓝 0) :=
  Iff.rfl

/-- The trivial potential `u = 0` has the exact direct scattering solution `(1, 0)` at every `k`. -/
theorem directScatteringSolution_zero (k : ℂ) :
    DirectScatteringSolution 0 k (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun z ↦ ?_, fun z ↦ ?_, ?_, ?_⟩
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp
  · exact tendsto_const_nhds

/-- The direct scattering transform
$\mathcal{R}(u)(k) = \frac{1}{\pi} \int_{\mathbb{C}} e_k(z) u(z) \mu_1(z,k)\,dA(z)$
(`\eqref{DSII.direct.map}`). -/
@[expose] def directScatteringTransform (u : 𝓢(ℂ, ℂ))
    (μ₁ : ℂ → ℂ → ℂ) (k : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, phaseKernel k z * u z * μ₁ z k

/-- Defining formula for `directScatteringTransform`. -/
theorem directScatteringTransform_apply (u : 𝓢(ℂ, ℂ)) (μ₁ : ℂ → ℂ → ℂ) (k : ℂ) :
    directScatteringTransform u μ₁ k =
      (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, phaseKernel k z * u z * μ₁ z k :=
  rfl

/-- **Lemma 3.1(i)**: if $u^\flat = -u$ and $(\mu_1, \mu_2)$ solves
`\eqref{DSII.direct}` for $u$ at $k$, then $(\mu_1, -\mu_2)$ solves `\eqref{DSII.direct}` for
$u^\flat$ at $k$. -/
theorem directScatteringSolution_neg {u : 𝓢(ℂ, ℂ)} {k : ℂ} {μ₁ μ₂ : ℂ → ℂ}
    (h : DirectScatteringSolution u k μ₁ μ₂) :
    DirectScatteringSolution (-u) k μ₁ (-μ₂) := by
  rcases h with ⟨hcd1, hcd2, heq1, heq2, hlim1, hlim2⟩
  refine ⟨hcd1, hcd2.neg, fun z ↦ ?_, fun z ↦ ?_, hlim1, ?_⟩
  · simp only [Pi.neg_apply, neg_apply, map_neg, heq1 z]
    ring
  · have hneg2 : TauCeti.conjWirtingerDeriv (-μ₂) z 1 =
        -TauCeti.conjWirtingerDeriv μ₂ z 1 := by
      have hd : DifferentiableAt ℝ μ₂ z := (hcd2.differentiable one_ne_zero).differentiableAt
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, fderiv_neg]
      simp only [neg_apply, smul_eq_mul]
      ring
    rw [hneg2, heq2 z]
    simp only [neg_apply]
    ring
  · change Tendsto (fun z ↦ -μ₂ z) (cocompact ℂ) (𝓝 0)
    simpa only [neg_zero] using hlim2.neg

/-- **Lemma 3.1(i)**: if $u^\flat = -u$, then
$\mathcal{R}(u^\flat)(k) = -\mathcal{R}(u)(k)$. -/
theorem directScatteringTransform_neg (u : 𝓢(ℂ, ℂ)) (μ₁ : ℂ → ℂ → ℂ) (k : ℂ) :
    directScatteringTransform (-u) μ₁ k = -directScatteringTransform u μ₁ k := by
  simp only [directScatteringTransform, neg_apply, mul_neg, neg_mul, integral_neg]

/-- **Lemma 3.1(ii)**: if $u^\flat(z) = -u(-z)$ and $(\mu_1, \mu_2)$ solves
`\eqref{DSII.direct}` for $u$ at $-k$, then $(z \mapsto \mu_1(-z), z \mapsto \mu_2(-z))$ solves
`\eqref{DSII.direct}` for $u^\flat$ at $k$. -/
theorem directScatteringSolution_neg_arg {u uFlat : 𝓢(ℂ, ℂ)}
    (huFlat : ∀ z : ℂ, uFlat z = -u (-z)) {k : ℂ} {μ₁ μ₂ : ℂ → ℂ}
    (h : DirectScatteringSolution u (-k) μ₁ μ₂) :
    DirectScatteringSolution uFlat k (fun z ↦ μ₁ (-z)) (fun z ↦ μ₂ (-z)) := by
  rcases h with ⟨hcd1, hcd2, heq1, heq2, hlim1, hlim2⟩
  refine ⟨hcd1.comp contDiff_neg, hcd2.comp contDiff_neg, fun z ↦ ?_, fun z ↦ ?_, ?_, ?_⟩
  · have h1 : TauCeti.conjWirtingerDeriv (fun w ↦ μ₁ (-w)) z 1 =
        -TauCeti.conjWirtingerDeriv μ₁ (-z) 1 := by
      have hd : DifferentiableAt ℝ μ₁ (-z) := (hcd1.differentiable one_ne_zero).differentiableAt
      have hneg_fd : fderiv ℝ (Neg.neg : ℂ → ℂ) z = -ContinuousLinearMap.id ℝ ℂ :=
        (-ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.fderiv
      change TauCeti.conjWirtingerDeriv (μ₁ ∘ Neg.neg) z 1 = _
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
        fderiv_comp z hd ((hasFDerivAt_id z).neg).differentiableAt, hneg_fd]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        map_neg, smul_eq_mul, mul_one]
      ring
    rw [h1, heq1 (-z), huFlat z, phaseKernel_neg_neg]
    ring
  · have h2 : TauCeti.conjWirtingerDeriv (fun w ↦ μ₂ (-w)) z 1 =
        -TauCeti.conjWirtingerDeriv μ₂ (-z) 1 := by
      have hd : DifferentiableAt ℝ μ₂ (-z) := (hcd2.differentiable one_ne_zero).differentiableAt
      have hneg_fd : fderiv ℝ (Neg.neg : ℂ → ℂ) z = -ContinuousLinearMap.id ℝ ℂ :=
        (-ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.fderiv
      change TauCeti.conjWirtingerDeriv (μ₂ ∘ Neg.neg) z 1 = _
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
        fderiv_comp z hd ((hasFDerivAt_id z).neg).differentiableAt, hneg_fd]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        map_neg, smul_eq_mul, mul_one]
      ring
    rw [h2, heq2 (-z), huFlat z, phaseKernel_neg_neg]
    ring
  · exact hlim1.comp (Homeomorph.neg ℂ).isClosedEmbedding.tendsto_cocompact
  · exact hlim2.comp (Homeomorph.neg ℂ).isClosedEmbedding.tendsto_cocompact

/-- **Lemma 3.1(ii)**: if $u^\flat(z) = -u(-z)$ and
$\mu_1^\flat(z, k) = \mu_1(-z, -k)$, then $\mathcal{R}(u^\flat)(k) = -\mathcal{R}(u)(-k)$. -/
theorem directScatteringTransform_neg_arg {u uFlat : 𝓢(ℂ, ℂ)}
    (huFlat : ∀ z : ℂ, uFlat z = -u (-z)) {μ₁ μ₁Flat : ℂ → ℂ → ℂ}
    (hμ : ∀ z k : ℂ, μ₁Flat z k = μ₁ (-z) (-k)) (k : ℂ) :
    directScatteringTransform uFlat μ₁Flat k = -directScatteringTransform u μ₁ (-k) := by
  simp only [directScatteringTransform]
  have hfun : (fun z : ℂ ↦ phaseKernel k z * uFlat z * μ₁Flat z k) =
      fun z : ℂ ↦ -(phaseKernel (-k) (-z) * u (-z) * μ₁ (-z) (-k)) := by
    funext z
    rw [huFlat z, hμ z k, phaseKernel_neg_neg]
    ring
  rw [hfun, integral_neg,
    MeasureTheory.integral_neg_eq_self (fun z : ℂ ↦ phaseKernel (-k) z * u z * μ₁ z (-k)) volume]
  ring

/-- **Lemma 3.1(iii) differential Wronskian**: if $u^\flat = \overline{u}$,
$(\mu_1, \mu_2)$ solves `\eqref{DSII.direct}` for $u$ at $-k$, and $(\mu_1^\flat, \mu_2^\flat)$
solves `\eqref{DSII.direct}` for $u^\flat$ at $k$, then
$\overline{\partial}_z(\mu_2^\flat \mu_1) = \partial_z(\overline{\mu_1^\flat} \overline{\mu_2})$. -/
theorem directScatteringConjugate_wronskian_eq {u uFlat : 𝓢(ℂ, ℂ)}
    (huFlat : ∀ z : ℂ, uFlat z = starRingEnd ℂ (u z)) {k : ℂ}
    {μ₁ μ₂ μ₁Flat μ₂Flat : ℂ → ℂ}
    (h : DirectScatteringSolution u (-k) μ₁ μ₂)
    (hFlat : DirectScatteringSolution uFlat k μ₁Flat μ₂Flat) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w ↦ μ₂Flat w * μ₁ w) z 1 =
      TauCeti.wirtingerDeriv
        (fun w ↦ starRingEnd ℂ (μ₁Flat w) * starRingEnd ℂ (μ₂ w)) z 1 := by
  rcases h with ⟨hcd1, hcd2, heq1, heq2, _, _⟩
  rcases hFlat with ⟨hcd1F, hcd2F, heq1F, heq2F, _, _⟩
  have hd1 : DifferentiableAt ℝ μ₁ z := (hcd1.differentiable one_ne_zero).differentiableAt
  have hd2 : DifferentiableAt ℝ μ₂ z := (hcd2.differentiable one_ne_zero).differentiableAt
  have hd1F : DifferentiableAt ℝ μ₁Flat z := (hcd1F.differentiable one_ne_zero).differentiableAt
  have hd2F : DifferentiableAt ℝ μ₂Flat z := (hcd2F.differentiable one_ne_zero).differentiableAt
  have hconj_prod : (fun w ↦ starRingEnd ℂ (μ₁Flat w) * starRingEnd ℂ (μ₂ w)) =
      fun w ↦ starRingEnd ℂ (μ₁Flat w * μ₂ w) := by
    funext w; simp [map_mul]
  rw [conjWirtingerDeriv_mul_apply_one hd2F hd1, heq2F z, heq1 z, huFlat z, hconj_prod]
  have hstar : TauCeti.wirtingerDeriv (fun w ↦ starRingEnd ℂ (μ₁Flat w * μ₂ w)) z 1 =
      starRingEnd ℂ (TauCeti.conjWirtingerDeriv (fun w ↦ μ₁Flat w * μ₂ w) z 1) := by
    rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
    have hfd : HasFDerivAt (fun w ↦ starRingEnd ℂ (μ₁Flat w * μ₂ w))
        ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ (fun w ↦ μ₁Flat w * μ₂ w) z)) z :=
      Complex.conjCLE.hasFDerivAt.comp z (hd1F.mul hd2).hasFDerivAt
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.conj_I, smul_eq_mul,
      map_add, map_mul, map_inv₀, map_ofNat]
    ring
  rw [hstar, conjWirtingerDeriv_mul_apply_one hd1F hd2, heq1F z, heq2 z, huFlat z]
  simp only [map_add, map_mul, map_inv₀, map_ofNat,
    conj_phaseKernel, neg_neg, starRingEnd_self_apply]
  ring

/-- **Lemma 3.1(iii) Wronskian integral identity**: for
$u^\flat = \overline{u}$ and solutions $(\mu_1, \mu_2)$, $(\mu_1^\flat, \mu_2^\flat)$ of
`\eqref{DSII.direct}` at $-k$ and $k$, integrating the differential Wronskian
`directScatteringConjugate_wronskian_eq` via Cauchy–Pompeiu
(`Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic` at `n = 0`) yields
$$\mathcal{R}(u^\flat; \overline{\mu_1^\flat})(k) =
\mathcal{R}(\overline{u}; \mu_1(\cdot, -k))(k).$$ -/
theorem directScatteringConjugate_integral_eq {u uFlat : 𝓢(ℂ, ℂ)}
    (huFlat : ∀ z : ℂ, uFlat z = starRingEnd ℂ (u z)) {k : ℂ}
    {μ₁ μ₂ μ₁Flat μ₂Flat : ℂ → ℂ}
    (h : DirectScatteringSolution u (-k) μ₁ μ₂)
    (hFlat : DirectScatteringSolution uFlat k μ₁Flat μ₂Flat)
    (hintF : Integrable
      (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (fun w ↦ μ₂Flat w * (μ₁ w - 1)) z 1) volume)
    (hintG : Integrable
      (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (fun w ↦ μ₂ w * (μ₁Flat w - 1)) z 1) volume)
    (hasyF : (fun z : ℂ ↦ μ₂Flat z * (μ₁ z - 1)) =o[Bornology.cobounded ℂ]
      fun z : ℂ ↦ ‖z‖ ^ (-(1 : ℤ)))
    (hasyG : (fun z : ℂ ↦ μ₂ z * (μ₁Flat z - 1)) =o[Bornology.cobounded ℂ]
      fun z : ℂ ↦ ‖z‖ ^ (-(1 : ℤ)))
    (hint_lhs : Integrable
      (fun z : ℂ ↦ phaseKernel k z * uFlat z * starRingEnd ℂ (μ₁Flat z)) volume)
    (hint_rhs : Integrable (fun z : ℂ ↦ phaseKernel k z * starRingEnd ℂ (u z) * μ₁ z) volume) :
    directScatteringTransform uFlat (fun z _ ↦ starRingEnd ℂ (μ₁Flat z)) k =
      directScatteringTransform (SchwartzMap.conjSchwartz u) (fun z _ ↦ μ₁ z) k := by
  have hwr := fun z ↦ directScatteringConjugate_wronskian_eq huFlat h hFlat z
  rcases h with ⟨hcd1, hcd2, _, heq2, _, _⟩
  rcases hFlat with ⟨hcd1F, hcd2F, _, heq2F, _, _⟩
  let F : ℂ → ℂ := fun w ↦ μ₂Flat w * (μ₁ w - 1)
  let G : ℂ → ℂ := fun w ↦ μ₂ w * (μ₁Flat w - 1)
  have hF_cd : ContDiff ℝ 1 F := hcd2F.mul (hcd1.sub contDiff_const)
  have hG_cd : ContDiff ℝ 1 G := hcd2.mul (hcd1F.sub contDiff_const)
  have hF_asy : (fun z : ℂ ↦ F z - (0 + ∑ j : Fin 1, (0 : ℂ) / z ^ ((j : ℕ) + 1)))
      =o[Bornology.cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (-(0 + 1 : ℤ)) := by
    simpa [F] using hasyF
  have hG_asy : (fun z : ℂ ↦ G z - (0 + ∑ j : Fin 1, (0 : ℂ) / z ^ ((j : ℕ) + 1)))
      =o[Bornology.cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (-(0 + 1 : ℤ)) := by
    simpa [G] using hasyG
  have hintF0 : Integrable (fun z : ℂ ↦ z ^ 0 * TauCeti.conjWirtingerDeriv F z 1) volume := by
    simpa [F] using hintF
  have hintG0 : Integrable (fun z : ℂ ↦ z ^ 0 * TauCeti.conjWirtingerDeriv G z 1) volume := by
    simpa [G] using hintG
  have hI_F : ∫ z : ℂ, TauCeti.conjWirtingerDeriv F z 1 = 0 := by
    have h0 := Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic
      (a₀ := (0 : ℂ)) (c := fun _ : Fin 1 ↦ (0 : ℂ)) hF_cd hintF0 hF_asy
    simp only [pow_zero, one_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hI_G : ∫ z : ℂ, TauCeti.conjWirtingerDeriv G z 1 = 0 := by
    have h0 := Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic
      (a₀ := (0 : ℂ)) (c := fun _ : Fin 1 ↦ (0 : ℂ)) hG_cd hintG0 hG_asy
    simp only [pow_zero, one_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  let Gconj : ℂ → ℂ := fun w ↦ starRingEnd ℂ (G w)
  have hGconj_d : ∀ z : ℂ, TauCeti.wirtingerDeriv Gconj z 1 =
      starRingEnd ℂ (TauCeti.conjWirtingerDeriv G z 1) := by
    intro z
    have hdG : DifferentiableAt ℝ G z := (hG_cd.differentiable one_ne_zero).differentiableAt
    rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
    have hfd : HasFDerivAt Gconj
        ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ G z)) z :=
      Complex.conjCLE.hasFDerivAt.comp z hdG.hasFDerivAt
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.conj_I, smul_eq_mul,
      map_add, map_mul, map_inv₀, map_ofNat]
    ring
  have hI_Gconj : ∫ z : ℂ, TauCeti.wirtingerDeriv Gconj z 1 = 0 := by
    have hrew : (fun z : ℂ ↦ TauCeti.wirtingerDeriv Gconj z 1) =
        fun z : ℂ ↦ starRingEnd ℂ (TauCeti.conjWirtingerDeriv G z 1) := funext hGconj_d
    rw [hrew, integral_conj, hI_G, map_zero]
  have hintGconj : Integrable (fun z : ℂ ↦ TauCeti.wirtingerDeriv Gconj z 1) volume := by
    have hrew : (fun z : ℂ ↦ TauCeti.wirtingerDeriv Gconj z 1) =
        fun z : ℂ ↦ Complex.conjCLE (TauCeti.conjWirtingerDeriv G z 1) := funext hGconj_d
    rw [hrew]
    exact Complex.conjCLE.integrable_comp_iff.mpr hintG
  have hdiff_pt : ∀ z : ℂ,
      TauCeti.conjWirtingerDeriv F z 1 - TauCeti.wirtingerDeriv Gconj z 1 =
        (2 : ℂ)⁻¹ * (phaseKernel k z * starRingEnd ℂ (u z) * μ₁ z -
          phaseKernel k z * uFlat z * starRingEnd ℂ (μ₁Flat z)) := by
    intro z
    have hd1 : DifferentiableAt ℝ μ₁ z := (hcd1.differentiable one_ne_zero).differentiableAt
    have hd2 : DifferentiableAt ℝ μ₂ z := (hcd2.differentiable one_ne_zero).differentiableAt
    have hd1F : DifferentiableAt ℝ μ₁Flat z := (hcd1F.differentiable one_ne_zero).differentiableAt
    have hd2F : DifferentiableAt ℝ μ₂Flat z := (hcd2F.differentiable one_ne_zero).differentiableAt
    have hF_expand : TauCeti.conjWirtingerDeriv F z 1 =
        TauCeti.conjWirtingerDeriv (fun w ↦ μ₂Flat w * μ₁ w) z 1 -
          TauCeti.conjWirtingerDeriv μ₂Flat z 1 := by
      have hrew : F = (fun w ↦ μ₂Flat w * μ₁ w) - μ₂Flat := by
        ext w; simp only [F, Pi.sub_apply]; ring
      rw [hrew, TauCeti.conjWirtingerDeriv_sub
        (g₁ := fun w ↦ μ₂Flat w * μ₁ w) (g₂ := μ₂Flat) (hd2F.mul hd1) hd2F]
      rfl
    have hG_expand : TauCeti.conjWirtingerDeriv G z 1 =
        TauCeti.conjWirtingerDeriv (fun w ↦ μ₂ w * μ₁Flat w) z 1 -
          TauCeti.conjWirtingerDeriv μ₂ z 1 := by
      have hrew : G = (fun w ↦ μ₂ w * μ₁Flat w) - μ₂ := by
        ext w; simp only [G, Pi.sub_apply]; ring
      rw [hrew, TauCeti.conjWirtingerDeriv_sub
        (g₁ := fun w ↦ μ₂ w * μ₁Flat w) (g₂ := μ₂) (hd2.mul hd1F) hd2]
      rfl
    have hprod_conj : starRingEnd ℂ (TauCeti.conjWirtingerDeriv (fun w ↦ μ₂ w * μ₁Flat w) z 1) =
        TauCeti.wirtingerDeriv (fun w ↦ starRingEnd ℂ (μ₁Flat w) * starRingEnd ℂ (μ₂ w)) z 1 := by
      have hrew : (fun w ↦ starRingEnd ℂ (μ₁Flat w) * starRingEnd ℂ (μ₂ w)) =
          fun w ↦ starRingEnd ℂ (μ₂ w * μ₁Flat w) := by
        ext w; simp [map_mul, mul_comm]
      rw [hrew, TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
      have hfd : HasFDerivAt (fun w ↦ starRingEnd ℂ (μ₂ w * μ₁Flat w))
          ((Complex.conjCLE.toContinuousLinearMap).comp
            (fderiv ℝ (fun w ↦ μ₂ w * μ₁Flat w) z)) z :=
        Complex.conjCLE.hasFDerivAt.comp z (hd2.mul hd1F).hasFDerivAt
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, Complex.conj_I, smul_eq_mul,
        map_add, map_mul, map_inv₀, map_ofNat]
      ring
    rw [hF_expand, hGconj_d z, hG_expand, map_sub, hprod_conj, hwr z, heq2F z, heq2 z]
    simp only [map_mul, map_inv₀, map_ofNat, conj_phaseKernel, neg_neg, starRingEnd_self_apply]
    ring
  have hint_sub : ∫ z : ℂ,
      (TauCeti.conjWirtingerDeriv F z 1 - TauCeti.wirtingerDeriv Gconj z 1) = 0 := by
    rw [integral_sub hintF hintGconj, hI_F, hI_Gconj, sub_zero]
  have hrew_sub : (fun z : ℂ ↦
      TauCeti.conjWirtingerDeriv F z 1 - TauCeti.wirtingerDeriv Gconj z 1) =
      fun z : ℂ ↦ (2 : ℂ)⁻¹ * (phaseKernel k z * starRingEnd ℂ (u z) * μ₁ z -
        phaseKernel k z * uFlat z * starRingEnd ℂ (μ₁Flat z)) := funext hdiff_pt
  rw [hrew_sub, integral_const_mul, mul_eq_zero] at hint_sub
  have hzero : ∫ z : ℂ, (phaseKernel k z * starRingEnd ℂ (u z) * μ₁ z -
      phaseKernel k z * uFlat z * starRingEnd ℂ (μ₁Flat z)) = 0 :=
    hint_sub.resolve_left (by norm_num)
  rw [integral_sub hint_rhs hint_lhs, sub_eq_zero] at hzero
  simp only [directScatteringTransform, SchwartzMap.conjSchwartz_apply, hzero]

/-- A solution $(\nu_1(z, \cdot), \nu_2(z, \cdot))$ to the inverse scattering
$\overline{\partial}$-problem `\eqref{DSII.inverse}` at spatial point `z : ℂ` for scattering
data `r : 𝓢(ℂ, ℂ)`. -/
@[expose] def InverseScatteringSolution (r : 𝓢(ℂ, ℂ)) (z : ℂ) (ν₁ ν₂ : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 ν₁ ∧ ContDiff ℝ 1 ν₂ ∧
    (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₁ k 1 =
      (2 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ k)) ∧
    (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₂ k 1 =
      (2 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₁ k)) ∧
    Tendsto (fun k : ℂ ↦ ν₁ k - 1) (cocompact ℂ) (𝓝 0) ∧
    Tendsto ν₂ (cocompact ℂ) (𝓝 0)

/-- Characterization lemma for `InverseScatteringSolution`. -/
theorem inverseScatteringSolution_iff (r : 𝓢(ℂ, ℂ)) (z : ℂ) (ν₁ ν₂ : ℂ → ℂ) :
    InverseScatteringSolution r z ν₁ ν₂ ↔
      ContDiff ℝ 1 ν₁ ∧ ContDiff ℝ 1 ν₂ ∧
        (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₁ k 1 =
          (2 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ k)) ∧
        (∀ k : ℂ, TauCeti.conjWirtingerDeriv ν₂ k 1 =
          (2 : ℂ)⁻¹ * phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₁ k)) ∧
        Tendsto (fun k : ℂ ↦ ν₁ k - 1) (cocompact ℂ) (𝓝 0) ∧
        Tendsto ν₂ (cocompact ℂ) (𝓝 0) :=
  Iff.rfl

/-- The trivial scattering data `r = 0` has the exact inverse scattering solution `(1, 0)`. -/
theorem inverseScatteringSolution_zero (z : ℂ) :
    InverseScatteringSolution 0 z (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp
  · exact tendsto_const_nhds

/-- Integral equation form of `\eqref{DSII.inverse}` (Section 3, p. 4): when the right-hand
side products lie in `𝓢(ℂ, ℂ)`, `ν₁(k) = 1 + (1/2) bar∂_k⁻¹ (e_k(z) conj r * conj ν₂)` and
`ν₂(k) = (1/2) bar∂_k⁻¹ (e_k(z) conj r * conj ν₁)`. -/
theorem inverseScatteringSolution_integral_eq {r : 𝓢(ℂ, ℂ)} {z : ℂ} {ν₁ ν₂ : ℂ → ℂ}
    (h : InverseScatteringSolution r z ν₁ ν₂) (rhs₁ rhs₂ : 𝓢(ℂ, ℂ))
    (hrhs₁ : ∀ k : ℂ, rhs₁ k = phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₂ k))
    (hrhs₂ : ∀ k : ℂ, rhs₂ k = phaseKernel k z * starRingEnd ℂ (r k) * starRingEnd ℂ (ν₁ k)) :
    (∀ k : ℂ, ν₁ k = 1 + (2 : ℂ)⁻¹ * dbarInv rhs₁ k) ∧
      (∀ k : ℂ, ν₂ k = (2 : ℂ)⁻¹ * dbarInv rhs₂ k) := by
  rcases h with ⟨hcd1, hcd2, heq1, heq2, hlim1, hlim2⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · let g₁ : ℂ → ℂ := fun w ↦ ν₁ w - 1 - (2 : ℂ)⁻¹ * dbarInv rhs₁ w
    have hg₁_diff : Differentiable ℝ g₁ :=
      (((hcd1.differentiable one_ne_zero).sub (differentiable_const 1)).sub
        (((SchwartzMap.contDiff_cauchyTransform rhs₁).differentiable
          (by simp)).const_mul (2 : ℂ)⁻¹))
    have hg₁_dbar : ∀ w : ℂ, TauCeti.conjWirtingerDeriv g₁ w = 0 := by
      intro w
      ext v
      have h1 : TauCeti.conjWirtingerDeriv g₁ w 1 = 0 := by
        have hd1 : DifferentiableAt ℝ (fun ζ ↦ ν₁ ζ - 1) w :=
          ((hcd1.differentiable one_ne_zero).sub (differentiable_const 1)).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun ζ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₁ ζ) w :=
          (((SchwartzMap.contDiff_cauchyTransform rhs₁).differentiable
            (by simp)).const_mul (2 : ℂ)⁻¹).differentiableAt
        have hd_sub : TauCeti.conjWirtingerDeriv (fun ζ ↦ ν₁ ζ - 1) w 1 =
            TauCeti.conjWirtingerDeriv ν₁ w 1 := by
          change TauCeti.conjWirtingerDeriv (ν₁ - fun _ ↦ (1 : ℂ)) w 1 = _
          rw [TauCeti.conjWirtingerDeriv_sub
            ((hcd1.differentiable one_ne_zero).differentiableAt) (differentiableAt_const 1),
            sub_apply, (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero,
            zero_apply, sub_zero]
        have hd_mul : TauCeti.conjWirtingerDeriv (fun ζ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₁ ζ) w 1 =
            (2 : ℂ)⁻¹ * rhs₁ w := by
          have hc : DifferentiableAt ℝ (dbarInv rhs₁) w :=
            ((SchwartzMap.contDiff_cauchyTransform rhs₁).differentiable
              (by simp)).differentiableAt
          rw [conjWirtingerDeriv_mul_apply_one (differentiableAt_const _) hc,
            (differentiableAt_const _).conjWirtingerDeriv_eq_zero, zero_apply,
            dbar_dbarInv]
          ring
        change TauCeti.conjWirtingerDeriv
          ((fun ζ ↦ ν₁ ζ - 1) - (fun ζ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₁ ζ)) w 1 = 0
        rw [TauCeti.conjWirtingerDeriv_sub hd1 hd2, sub_apply, hd_sub, hd_mul,
          heq1 w, hrhs₁ w]
        ring
      have hv : v = v • (1 : ℂ) := ((smul_eq_mul v 1).trans (mul_one v)).symm
      rw [hv, map_smulₛₗ, h1, smul_zero, zero_apply]
    have hg₁_hol : Differentiable ℂ g₁ := fun w ↦
      (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hg₁_diff w)).mpr (hg₁_dbar w)
    have hg₁_lim : Tendsto g₁ (cocompact ℂ) (𝓝 0) := by
      have hct : Tendsto (fun w : ℂ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₁ w) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        simpa only [dbarInv, mul_zero] using
          (SchwartzMap.tendsto_cauchyTransform_cobounded rhs₁).const_mul (2 : ℂ)⁻¹
      simpa only [g₁, sub_zero] using hlim1.sub hct
    have h0 := Differentiable.apply_eq_of_tendsto_cocompact hg₁_hol k hg₁_lim
    dsimp only [g₁] at h0
    linear_combination h0
  · let g₂ : ℂ → ℂ := fun w ↦ ν₂ w - (2 : ℂ)⁻¹ * dbarInv rhs₂ w
    have hg₂_diff : Differentiable ℝ g₂ :=
      ((hcd2.differentiable one_ne_zero).sub
        (((SchwartzMap.contDiff_cauchyTransform rhs₂).differentiable
          (by simp)).const_mul (2 : ℂ)⁻¹))
    have hg₂_dbar : ∀ w : ℂ, TauCeti.conjWirtingerDeriv g₂ w = 0 := by
      intro w
      ext v
      have h1 : TauCeti.conjWirtingerDeriv g₂ w 1 = 0 := by
        have hd1 : DifferentiableAt ℝ ν₂ w := (hcd2.differentiable one_ne_zero).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun ζ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₂ ζ) w :=
          (((SchwartzMap.contDiff_cauchyTransform rhs₂).differentiable
            (by simp)).const_mul (2 : ℂ)⁻¹).differentiableAt
        have hd_mul : TauCeti.conjWirtingerDeriv (fun ζ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₂ ζ) w 1 =
            (2 : ℂ)⁻¹ * rhs₂ w := by
          have hc : DifferentiableAt ℝ (dbarInv rhs₂) w :=
            ((SchwartzMap.contDiff_cauchyTransform rhs₂).differentiable
              (by simp)).differentiableAt
          rw [conjWirtingerDeriv_mul_apply_one (differentiableAt_const _) hc,
            (differentiableAt_const _).conjWirtingerDeriv_eq_zero, zero_apply,
            dbar_dbarInv]
          ring
        change TauCeti.conjWirtingerDeriv
          (ν₂ - fun ζ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₂ ζ) w 1 = 0
        rw [TauCeti.conjWirtingerDeriv_sub hd1 hd2, sub_apply, hd_mul,
          heq2 w, hrhs₂ w]
        ring
      have hv : v = v • (1 : ℂ) := ((smul_eq_mul v 1).trans (mul_one v)).symm
      rw [hv, map_smulₛₗ, h1, smul_zero, zero_apply]
    have hg₂_hol : Differentiable ℂ g₂ := fun w ↦
      (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero (hg₂_diff w)).mpr (hg₂_dbar w)
    have hg₂_lim : Tendsto g₂ (cocompact ℂ) (𝓝 0) := by
      have hct : Tendsto (fun w : ℂ ↦ (2 : ℂ)⁻¹ * dbarInv rhs₂ w) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        simpa only [dbarInv, mul_zero] using
          (SchwartzMap.tendsto_cauchyTransform_cobounded rhs₂).const_mul (2 : ℂ)⁻¹
      simpa only [g₂, sub_zero] using hlim2.sub hct
    have h0 := Differentiable.apply_eq_of_tendsto_cocompact hg₂_hol k hg₂_lim
    dsimp only [g₂] at h0
    linear_combination h0

/-- The inverse scattering transform
$\mathcal{I}(r)(z) = \frac{1}{\pi} \int_{\mathbb{C}} e_{-k}(z) r(k) \nu_1(z, k)\,dA(k)$
(`\eqref{DSII.inverse.map}`). -/
@[expose] def inverseScatteringTransform (r : 𝓢(ℂ, ℂ))
    (ν₁ : ℂ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, phaseKernel (-k) z * r k * ν₁ z k

/-- Defining formula for `inverseScatteringTransform`. -/
theorem inverseScatteringTransform_apply (r : 𝓢(ℂ, ℂ)) (ν₁ : ℂ → ℂ → ℂ) (z : ℂ) :
    inverseScatteringTransform r ν₁ z =
      (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, phaseKernel (-k) z * r k * ν₁ z k :=
  rfl

/-- Dispersion relation $\varphi_{\mathrm{DS}}(k) = k^2 + \overline{k}^2$ (`\eqref{varphi.DS}`). -/
@[expose] def varphiDS (k : ℂ) : ℂ :=
  k ^ 2 + starRingEnd ℂ k ^ 2

/-- Defining formula for `varphiDS`. -/
theorem varphiDS_apply (k : ℂ) :
    varphiDS k = k ^ 2 + starRingEnd ℂ k ^ 2 :=
  rfl

/-- Dispersion relation $\varphi_{\mathrm{mNV}}(k) = (-i)(\overline{k}^3 - k^3)$
(`\eqref{varphi.mNV}`). -/
@[expose] def varphiMNV (k : ℂ) : ℂ :=
  -Complex.I * (starRingEnd ℂ k ^ 3 - k ^ 3)

/-- Defining formula for `varphiMNV`. -/
theorem varphiMNV_apply (k : ℂ) :
    varphiMNV k = -Complex.I * (starRingEnd ℂ k ^ 3 - k ^ 3) :=
  rfl

theorem varphiMNV_eq_I_sub (k : ℂ) :
    varphiMNV k = Complex.I * k ^ 3 - Complex.I * starRingEnd ℂ k ^ 3 := by
  simp only [varphiMNV]
  ring

theorem varphiMNV_real (k : ℂ) : (varphiMNV k).im = 0 := by
  have hconj : starRingEnd ℂ (varphiMNV k) = varphiMNV k := by
    simp only [varphiMNV, map_mul, map_neg, Complex.conj_I, map_sub, map_pow,
      starRingEnd_self_apply]
    ring
  have him : (starRingEnd ℂ (varphiMNV k)).im = -(varphiMNV k).im := Complex.conj_im _
  rw [hconj] at him
  linarith

/-- Time-dependent scattering data $r(t, k) = e^{i t \varphi(k)} r_0(k)$ (`\eqref{phase.moves}`). -/
@[expose] def evolvedScatteringData (φ : ℂ → ℂ) (r₀ : ℂ → ℂ)
    (t : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * φ k) * r₀ k

/-- Defining formula for `evolvedScatteringData`. -/
theorem evolvedScatteringData_apply (φ : ℂ → ℂ) (r₀ : ℂ → ℂ) (t : ℝ) (k : ℂ) :
    evolvedScatteringData φ r₀ t k =
      Complex.exp (Complex.I * (t : ℂ) * φ k) * r₀ k :=
  rfl

end

end Papers.arxiv_2511_20579
