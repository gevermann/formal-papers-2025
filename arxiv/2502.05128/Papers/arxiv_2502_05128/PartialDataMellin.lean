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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2502_05128.Basic
public import TauCeti.Analysis.Fourier.FourierCoeffOn

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Decay

/-!
# Polar Coordinates and Angular Fourier Decomposition for Symmetric 2-Tensors

This module formalizes the polar-coordinate representation and angular Fourier decomposition for
recovering a smooth compactly supported symmetric $2$-tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ from partial-data generalized V-line
transforms $\mathcal{L}\mathbf{f}(\phi, d)$, $\mathcal{T}\mathbf{f}(\phi, d)$, and
$\mathcal{M}^{(1)}\mathbf{f}(\phi, d)$ under standard Lean axioms:

1. **Polar-coordinate tensor components**: `polarComp11`, `polarComp12`, `polarComp22`,
   $2\pi$-periodicity in the angular variable, and support vanishing outside $\mathbb{D}_R$.
2. **Angular Fourier coefficients of the tensor field and V-line data**: `tensorFourierA`,
   `tensorFourierB`, `tensorFourierC`, the reparametrized V-line data `vLineF`, `vLineG`, `vLineH`
   ($t = R - d$), and their angular Fourier coefficients `dataFourierF`, `dataFourierG`,
   `dataFourierH`, bridged to `fourierCoeffOn` and proved continuous in $r$.
3. **Pointwise Fourier convergence and uniqueness**: `hasSum_fourier_polarComp11`,
   `hasSum_fourier_polarComp12`, `hasSum_fourier_polarComp22`, and
   `fourier_uniqueness_polarComp`.

## Source correspondence

From `main.tex` (Section 4):
- Polar representation and reparametrized V-line data ($t = R - d$): `polarComp11`,
  `polarComp12`, `polarComp22`, `vLineF`, `vLineG`, `vLineH`.
- Angular Fourier coefficients and series expansions: `tensorFourierA`, `tensorFourierB`,
  `tensorFourierC`, `dataFourierF`, `dataFourierG`, `dataFourierH`,
  `hasSum_fourier_polarComp11`, `hasSum_fourier_polarComp12`, `hasSum_fourier_polarComp22`,
  `fourier_uniqueness_polarComp`.

## Formalization notes

None in this module; see `Papers/arxiv_2502_05128/README.md` (`## Formalization Notes`) for
statement discrepancies in the Fourier and Mellin identities of Section 4.
-/

@[expose] public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section PolarFourier

/-- The $(1, 1)$-component $f_{11}(\beta, r)$ of a symmetric $2$-tensor field $\mathbf{f}$ in
polar coordinates $(r \cos \beta, r \sin \beta)$. -/
noncomputable def polarComp11 (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (β r : ℝ) : ℝ :=
  (f !₂[r * Real.cos β, r * Real.sin β]).comp ![0, 0]

lemma polarComp11_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) :
    polarComp11 f = fun β r : ℝ ↦ (f !₂[r * Real.cos β, r * Real.sin β]).comp ![0, 0] :=
  rfl

@[simp, grind =]
theorem polarComp11_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (β r : ℝ) :
    polarComp11 f β r = (f !₂[r * Real.cos β, r * Real.sin β]).comp ![0, 0] :=
  rfl

/-- The $(1, 2)$-component $f_{12}(\beta, r)$ of a symmetric $2$-tensor field $\mathbf{f}$ in
polar coordinates $(r \cos \beta, r \sin \beta)$. -/
noncomputable def polarComp12 (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (β r : ℝ) : ℝ :=
  (f !₂[r * Real.cos β, r * Real.sin β]).comp ![0, 1]

lemma polarComp12_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) :
    polarComp12 f = fun β r : ℝ ↦ (f !₂[r * Real.cos β, r * Real.sin β]).comp ![0, 1] :=
  rfl

@[simp, grind =]
theorem polarComp12_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (β r : ℝ) :
    polarComp12 f β r = (f !₂[r * Real.cos β, r * Real.sin β]).comp ![0, 1] :=
  rfl

/-- The $(2, 2)$-component $f_{22}(\beta, r)$ of a symmetric $2$-tensor field $\mathbf{f}$ in
polar coordinates $(r \cos \beta, r \sin \beta)$. -/
noncomputable def polarComp22 (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (β r : ℝ) : ℝ :=
  (f !₂[r * Real.cos β, r * Real.sin β]).comp ![1, 1]

lemma polarComp22_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) :
    polarComp22 f = fun β r : ℝ ↦ (f !₂[r * Real.cos β, r * Real.sin β]).comp ![1, 1] :=
  rfl

@[simp, grind =]
theorem polarComp22_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (β r : ℝ) :
    polarComp22 f β r = (f !₂[r * Real.cos β, r * Real.sin β]).comp ![1, 1] :=
  rfl

private lemma polarVec_eq_circlePoint (β r : ℝ) :
    !₂[r * Real.cos β, r * Real.sin β] = circlePoint r β :=
  rfl

private lemma norm_polarVec (β r : ℝ) :
    ‖!₂[r * Real.cos β, r * Real.sin β]‖ = |r| :=
  norm_circlePoint r β

private lemma polarVec_eq_smul_single (β r : ℝ) :
    !₂[r * Real.cos β, r * Real.sin β] =
      (r * Real.cos β) • EuclideanSpace.single 0 (1 : ℝ) +
        (r * Real.sin β) • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma contDiff_polarVec :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ !₂[p.2 * Real.cos p.1, p.2 * Real.sin p.1]) := by
  have h : (fun p : ℝ × ℝ ↦ !₂[p.2 * Real.cos p.1, p.2 * Real.sin p.1]) =
      fun p : ℝ × ℝ ↦ (p.2 * Real.cos p.1) • EuclideanSpace.single 0 (1 : ℝ) +
        (p.2 * Real.sin p.1) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext p i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (polarVec_eq_smul_single p.1 p.2)
  rw [h]
  fun_prop

private noncomputable def compCLM (idx : Fin 2 → Fin 2) : SymmetricTensor 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.comp idx
      map_add' := fun T S ↦ T.comp_add S idx
      map_smul' := fun c T ↦ SymmetricTensor.comp_smul c T idx }
    1 fun T ↦ by
      change |T.comp idx| ≤ 1 * ‖T‖
      rw [one_mul, SymmetricTensor.comp_apply, ← SymmetricTensor.coe_toContinuousMultilinearMap]
      refine (T.toContinuousMultilinearMap.le_opNorm _).trans_eq ?_
      rw [SymmetricTensor.norm_toContinuousMultilinearMap]
      have h1 : ∀ k : Fin 2, ‖EuclideanSpace.single (idx k) (1 : ℝ)‖ = 1 := fun k ↦ by
        simp [PiLp.norm_single]
      simp [h1]

theorem polarComp11_add_two_pi (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (β r : ℝ) :
    polarComp11 f (β + 2 * Real.pi) r = polarComp11 f β r := by
  simp [polarComp11_apply]

theorem polarComp12_add_two_pi (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (β r : ℝ) :
    polarComp12 f (β + 2 * Real.pi) r = polarComp12 f β r := by
  simp [polarComp12_apply]

theorem polarComp22_add_two_pi (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (β r : ℝ) :
    polarComp22 f (β + 2 * Real.pi) r = polarComp22 f β r := by
  simp [polarComp22_apply]

theorem polarComp11_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (β : ℝ) {r : ℝ} (hr : R ≤ r) :
    polarComp11 f β r = 0 := by
  have hnorm : R ≤ ‖!₂[r * Real.cos β, r * Real.sin β]‖ := by
    rw [norm_polarVec]
    exact hr.trans (le_abs_self r)
  simp [polarComp11_apply, eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm]

theorem polarComp12_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (β : ℝ) {r : ℝ} (hr : R ≤ r) :
    polarComp12 f β r = 0 := by
  have hnorm : R ≤ ‖!₂[r * Real.cos β, r * Real.sin β]‖ := by
    rw [norm_polarVec]
    exact hr.trans (le_abs_self r)
  simp [polarComp12_apply, eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm]

theorem polarComp22_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (β : ℝ) {r : ℝ} (hr : R ≤ r) :
    polarComp22 f β r = 0 := by
  have hnorm : R ≤ ‖!₂[r * Real.cos β, r * Real.sin β]‖ := by
    rw [norm_polarVec]
    exact hr.trans (le_abs_self r)
  simp [polarComp22_apply, eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm]

/-- The $n$-th angular Fourier coefficient $a_n(r)$ of $f_{11}(\beta, r)$. -/
noncomputable def tensorFourierA (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
    (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * n * β)

lemma tensorFourierA_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    tensorFourierA f n = fun r : ℝ ↦ (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * n * β) :=
  rfl

@[simp, grind =]
theorem tensorFourierA_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) :
    tensorFourierA f n r = (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * n * β) :=
  rfl

/-- The $n$-th angular Fourier coefficient $b_n(r)$ of $f_{12}(\beta, r)$. -/
noncomputable def tensorFourierB (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
    (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * n * β)

lemma tensorFourierB_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    tensorFourierB f n = fun r : ℝ ↦ (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * n * β) :=
  rfl

@[simp, grind =]
theorem tensorFourierB_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) :
    tensorFourierB f n r = (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * n * β) :=
  rfl

/-- The $n$-th angular Fourier coefficient $c_n(r)$ of $f_{22}(\beta, r)$. -/
noncomputable def tensorFourierC (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
    (polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * n * β)

lemma tensorFourierC_def (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    tensorFourierC f n = fun r : ℝ ↦ (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      (polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * n * β) :=
  rfl

@[simp, grind =]
theorem tensorFourierC_apply (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) :
    tensorFourierC f n r = (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      (polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * n * β) :=
  rfl

private lemma fourier_two_pi_eq (n : ℤ) (β : ℝ) :
    fourier n (β : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * n * β) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma fourierCoeffOn_two_pi_eq {a b : ℝ} (hab : a < b) (ha : a = 0)
    (hb : b = 2 * Real.pi) (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn hab g n =
      (1 / (2 * Real.pi)) • ∫ β in (0 : ℝ)..(2 * Real.pi),
        g β * Complex.exp (-Complex.I * n * β) := by
  subst ha hb
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero]
  congr 1
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

theorem tensorFourierA_eq_fourierCoeffOn (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) :
    tensorFourierA f n r =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun β ↦ (polarComp11 f β r : ℂ)) n := by
  exact (fourierCoeffOn_two_pi_eq _ rfl rfl _ n).symm

theorem tensorFourierB_eq_fourierCoeffOn (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) :
    tensorFourierB f n r =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun β ↦ (polarComp12 f β r : ℂ)) n := by
  exact (fourierCoeffOn_two_pi_eq _ rfl rfl _ n).symm

theorem tensorFourierC_eq_fourierCoeffOn (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (r : ℝ) :
    tensorFourierC f n r =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun β ↦ (polarComp22 f β r : ℂ)) n := by
  exact (fourierCoeffOn_two_pi_eq _ rfl rfl _ n).symm

theorem tensorFourierA_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {r : ℝ} (hr : R ≤ r) :
    tensorFourierA f n r = 0 := by
  have h0 : ∀ β, polarComp11 f β r = 0 := fun β ↦ polarComp11_eq_zero_of_le hf β hr
  simp_rw [tensorFourierA_apply, h0]
  simp

theorem tensorFourierB_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {r : ℝ} (hr : R ≤ r) :
    tensorFourierB f n r = 0 := by
  have h0 : ∀ β, polarComp12 f β r = 0 := fun β ↦ polarComp12_eq_zero_of_le hf β hr
  simp_rw [tensorFourierB_apply, h0]
  simp

theorem tensorFourierC_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {r : ℝ} (hr : R ≤ r) :
    tensorFourierC f n r = 0 := by
  have h0 : ∀ β, polarComp22 f β r = 0 := fun β ↦ polarComp22_eq_zero_of_le hf β hr
  simp_rw [tensorFourierC_apply, h0]
  simp

private lemma continuous_angular_integral (F : ℝ → ℝ → ℂ) (hF : Continuous F.uncurry) (n : ℤ) :
    Continuous (fun r : ℝ ↦ (1 / (2 * Real.pi)) •
      ∫ β in (0 : ℝ)..(2 * Real.pi), F β r * Complex.exp (-Complex.I * n * β)) := by
  refine Continuous.const_smul (c := (1 / (2 * Real.pi) : ℝ)) ?_
  rw [continuous_iff_continuousAt]
  intro r₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi) |>.prod
    (isCompact_Icc (a := r₀ - 1) (b := r₀ + 1))).exists_bound_of_continuousOn hF.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun r β : ℝ ↦ F β r * Complex.exp (-Complex.I * n * β))
    (bound := fun _ : ℝ ↦ M) ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
  · exact Eventually.of_forall fun r ↦
      ((hF.comp (continuous_id.prodMk continuous_const)).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (sub_one_lt r₀) (lt_add_one r₀)] with r hr
    filter_upwards with β
    intro hβ
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hβ
    have hnorm1 : ‖Complex.exp (-Complex.I * n * β)‖ = 1 := by
      have hre : (-Complex.I * (n : ℂ) * (β : ℂ)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, hnorm1, mul_one]
    exact hM (β, r) ⟨Ioc_subset_Icc_self hβ, ⟨hr.1.le, hr.2.le⟩⟩
  · exact Eventually.of_forall fun β _ ↦
      ((hF.comp (continuous_const.prodMk continuous_id)).continuousAt).mul continuousAt_const

theorem continuous_tensorFourierA {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (n : ℤ) : Continuous (tensorFourierA f n) := by
  have hF : Continuous (fun β r : ℝ ↦ (polarComp11 f β r : ℂ)).uncurry :=
    Complex.continuous_ofReal.comp ((compCLM ![0, 0]).continuous.comp
      (hf.comp contDiff_polarVec.continuous))
  exact continuous_angular_integral _ hF n

theorem continuous_tensorFourierB {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (n : ℤ) : Continuous (tensorFourierB f n) := by
  have hF : Continuous (fun β r : ℝ ↦ (polarComp12 f β r : ℂ)).uncurry :=
    Complex.continuous_ofReal.comp ((compCLM ![0, 1]).continuous.comp
      (hf.comp contDiff_polarVec.continuous))
  exact continuous_angular_integral _ hF n

theorem continuous_tensorFourierC {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (n : ℤ) : Continuous (tensorFourierC f n) := by
  have hF : Continuous (fun β r : ℝ ↦ (polarComp22 f β r : ℂ)).uncurry :=
    Complex.continuous_ofReal.comp ((compCLM ![1, 1]).continuous.comp
      (hf.comp contDiff_polarVec.continuous))
  exact continuous_angular_integral _ hF n

/-- Reparametrized longitudinal V-line transform $\mathcal{F}(\phi, t) =
\mathcal{L}\mathbf{f}(\phi, R - t)$. -/
noncomputable def vLineF (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (φ t : ℝ) : ℝ :=
  longitudinalVLineTransform R θ f φ (R - t)

lemma vLineF_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (φ : ℝ) :
    vLineF R θ f φ = fun t : ℝ ↦ longitudinalVLineTransform R θ f φ (R - t) :=
  rfl

@[simp, grind =]
theorem vLineF_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (φ t : ℝ) :
    vLineF R θ f φ t = longitudinalVLineTransform R θ f φ (R - t) :=
  rfl

/-- Reparametrized transverse V-line transform $\mathcal{G}(\phi, t) =
\mathcal{T}\mathbf{f}(\phi, R - t)$. -/
noncomputable def vLineG (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (φ t : ℝ) : ℝ :=
  transverseVLineTransform R θ f φ (R - t)

lemma vLineG_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (φ : ℝ) :
    vLineG R θ f φ = fun t : ℝ ↦ transverseVLineTransform R θ f φ (R - t) :=
  rfl

@[simp, grind =]
theorem vLineG_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (φ t : ℝ) :
    vLineG R θ f φ t = transverseVLineTransform R θ f φ (R - t) :=
  rfl

/-- Reparametrized mixed V-line transform $\mathcal{H}(\phi, t) =
\mathcal{M}^{(1)}\mathbf{f}(\phi, R - t)$. -/
noncomputable def vLineH (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (φ t : ℝ) : ℝ :=
  mixedVLineTransform R θ 1 f φ (R - t)

lemma vLineH_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (φ : ℝ) :
    vLineH R θ f φ = fun t : ℝ ↦ mixedVLineTransform R θ 1 f φ (R - t) :=
  rfl

@[simp, grind =]
theorem vLineH_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (φ t : ℝ) :
    vLineH R θ f φ t = mixedVLineTransform R θ 1 f φ (R - t) :=
  rfl

theorem vLineF_add_two_pi (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (φ t : ℝ) : vLineF R θ f (φ + 2 * Real.pi) t = vLineF R θ f φ t :=
  longitudinalVLineTransform_add_two_pi R θ f φ (R - t)

theorem vLineG_add_two_pi (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (φ t : ℝ) : vLineG R θ f (φ + 2 * Real.pi) t = vLineG R θ f φ t :=
  transverseVLineTransform_add_two_pi R θ f φ (R - t)

theorem vLineH_add_two_pi (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (φ t : ℝ) : vLineH R θ f (φ + 2 * Real.pi) t = vLineH R θ f φ t :=
  mixedVLineTransform_add_two_pi R θ 1 f φ (R - t)

/-- The $n$-th angular Fourier coefficient $F_n(t)$ of $\mathcal{F}(\phi, t)$. -/
noncomputable def dataFourierF (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (vLineF R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ)

lemma dataFourierF_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    dataFourierF R θ f n = fun t : ℝ ↦ (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (vLineF R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) :=
  rfl

@[simp, grind =]
theorem dataFourierF_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) :
    dataFourierF R θ f n t = (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (vLineF R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) :=
  rfl

/-- The $n$-th angular Fourier coefficient $G_n(t)$ of $\mathcal{G}(\phi, t)$. -/
noncomputable def dataFourierG (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (vLineG R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ)

lemma dataFourierG_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    dataFourierG R θ f n = fun t : ℝ ↦ (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (vLineG R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) :=
  rfl

@[simp, grind =]
theorem dataFourierG_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) :
    dataFourierG R θ f n t = (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (vLineG R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) :=
  rfl

/-- The $n$-th angular Fourier coefficient $H_n(t)$ of $\mathcal{H}(\phi, t)$. -/
noncomputable def dataFourierH (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (vLineH R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ)

lemma dataFourierH_def (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) :
    dataFourierH R θ f n = fun t : ℝ ↦ (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (vLineH R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) :=
  rfl

@[simp, grind =]
theorem dataFourierH_apply (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
    (n : ℤ) (t : ℝ) :
    dataFourierH R θ f n t = (1 / (2 * Real.pi)) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (vLineH R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) :=
  rfl

theorem dataFourierF_eq_fourierCoeffOn (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (t : ℝ) :
    dataFourierF R θ f n t =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun φ ↦ (vLineF R θ f φ t : ℂ)) n := by
  exact (fourierCoeffOn_two_pi_eq _ rfl rfl _ n).symm

theorem dataFourierG_eq_fourierCoeffOn (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (t : ℝ) :
    dataFourierG R θ f n t =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun φ ↦ (vLineG R θ f φ t : ℂ)) n := by
  exact (fourierCoeffOn_two_pi_eq _ rfl rfl _ n).symm

theorem dataFourierH_eq_fourierCoeffOn (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (t : ℝ) :
    dataFourierH R θ f n t =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
        (fun φ ↦ (vLineH R θ f φ t : ℂ)) n := by
  exact (fourierCoeffOn_two_pi_eq _ rfl rfl _ n).symm

private lemma hasSum_fourier_of_contDiff_periodic {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hper : Function.Periodic g (2 * Real.pi)) (β : ℝ) :
    HasSum (fun n : ℤ ↦
        fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) g n *
          Complex.exp (Complex.I * n * β))
      (g β) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
  let G : AddCircle (2 * Real.pi) → ℂ := hper.lift
  have hG_eq : ∀ α : ℝ, G (α : AddCircle (2 * Real.pi)) = g α := fun α ↦
    Function.Periodic.lift_coe hper α
  have hG_fun : (fun α : ℝ ↦ G (α : AddCircle (2 * Real.pi))) = g := funext hG_eq
  have hG_cd : ContDiff ℝ 2 (fun α : ℝ ↦ G (α : AddCircle (2 * Real.pi))) := by
    rw [hG_fun]
    exact hg
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (f := G) (k := 2) hG_cd
  have hsum_inv : Summable (fun n : ℤ ↦ C * ((n : ℝ) ^ 2)⁻¹) := by
    refine Summable.mul_left C ?_
    have hnat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
      simp only [← Real.rpow_natCast]
      exact Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat, by simp only [Int.cast_neg, neg_sq]; exact hnat⟩
  have hsum_coeff : Summable (fourierCoeff G) := by
    refine Summable.of_norm_bounded_eventually hsum_inv ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_
    simp only [Set.mem_singleton_iff]
    by_contra hn0
    apply hn
    have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn0)
    have hbd := hC n
    rw [sq_abs] at hbd
    exact (le_mul_inv_iff₀ hn_sq_pos).mpr (by simpa [mul_comm] using hbd)
  let G_cont : C(AddCircle (2 * Real.pi), ℂ) := ⟨G, continuous_coinduced_dom.mpr hg.continuous⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := G_cont) hsum_coeff
    (β : AddCircle (2 * Real.pi))
  have hcoeff_eq : ∀ n : ℤ, fourierCoeff G n = fourierCoeffOn h2pi_pos g n := fun n ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
    simp only [zero_add]
    exact congrFun (fourierCoeffOn_congr_ae h2pi_pos (.of_forall fun α ↦ hG_eq α)) n
  rw [← hG_eq β]
  refine hpt.congr_fun fun n ↦ ?_
  rw [smul_eq_mul, fourier_two_pi_eq, ← hcoeff_eq n]
  rfl

/-- Pointwise convergence of the angular Fourier series for $f_{11}(\beta, r)$. -/
theorem hasSum_fourier_polarComp11 {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ 2 f) (β r : ℝ) :
    HasSum (fun n : ℤ ↦ tensorFourierA f n r * Complex.exp (Complex.I * n * β))
      (polarComp11 f β r : ℂ) := by
  simp_rw [tensorFourierA_eq_fourierCoeffOn]
  have hcd : ContDiff ℝ 2 (fun α : ℝ ↦ (polarComp11 f α r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((compCLM ![0, 0]).contDiff.comp
      (hf.comp ((contDiff_polarVec.comp (contDiff_id.prodMk (contDiff_const (c := r)))).of_le
        (by norm_num))))
  exact hasSum_fourier_of_contDiff_periodic hcd
    (fun α ↦ by dsimp only; rw [polarComp11_add_two_pi]) β

/-- Pointwise convergence of the angular Fourier series for $f_{12}(\beta, r)$. -/
theorem hasSum_fourier_polarComp12 {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ 2 f) (β r : ℝ) :
    HasSum (fun n : ℤ ↦ tensorFourierB f n r * Complex.exp (Complex.I * n * β))
      (polarComp12 f β r : ℂ) := by
  simp_rw [tensorFourierB_eq_fourierCoeffOn]
  have hcd : ContDiff ℝ 2 (fun α : ℝ ↦ (polarComp12 f α r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((compCLM ![0, 1]).contDiff.comp
      (hf.comp ((contDiff_polarVec.comp (contDiff_id.prodMk (contDiff_const (c := r)))).of_le
        (by norm_num))))
  exact hasSum_fourier_of_contDiff_periodic hcd
    (fun α ↦ by dsimp only; rw [polarComp12_add_two_pi]) β

/-- Pointwise convergence of the angular Fourier series for $f_{22}(\beta, r)$. -/
theorem hasSum_fourier_polarComp22 {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ 2 f) (β r : ℝ) :
    HasSum (fun n : ℤ ↦ tensorFourierC f n r * Complex.exp (Complex.I * n * β))
      (polarComp22 f β r : ℂ) := by
  simp_rw [tensorFourierC_eq_fourierCoeffOn]
  have hcd : ContDiff ℝ 2 (fun α : ℝ ↦ (polarComp22 f α r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((compCLM ![1, 1]).contDiff.comp
      (hf.comp ((contDiff_polarVec.comp (contDiff_id.prodMk (contDiff_const (c := r)))).of_le
        (by norm_num))))
  exact hasSum_fourier_of_contDiff_periodic hcd
    (fun α ↦ by dsimp only; rw [polarComp22_add_two_pi]) β

private lemma eq_polarVec_of_norm {x : EuclideanSpace ℝ (Fin 2)} :
    ∃ β ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      x = !₂[‖x‖ * Real.cos β, ‖x‖ * Real.sin β] := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, ⟨le_rfl, (by positivity : (0 : ℝ) ≤ 2 * Real.pi)⟩, ?_⟩
    ext i
    fin_cases i <;> simp
  · let z : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
    have hz_norm : ‖z‖ = ‖x‖ := by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [z]
        ring
      nlinarith [norm_nonneg z, norm_nonneg x]
    have hz_ne : z ≠ 0 := by
      intro h0
      have hn : ‖x‖ = 0 := by simpa [h0] using hz_norm.symm
      exact hx (norm_eq_zero.mp hn)
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hx0 : x 0 = ‖x‖ * Real.cos z.arg := by
      have hcos : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hz_ne
      rw [hcos, hz_norm]
      have hzre : z.re = x 0 := by simp [z]
      rw [hzre]
      field_simp [hnx]
    have hx1 : x 1 = ‖x‖ * Real.sin z.arg := by
      have hsin : Real.sin z.arg = z.im / ‖z‖ := Complex.sin_arg z
      rw [hsin, hz_norm]
      have hzim : z.im = x 1 := by simp [z]
      rw [hzim]
      field_simp [hnx]
    obtain ⟨_, hhi⟩ := Complex.arg_mem_Ioc z
    rcases le_or_gt 0 z.arg with hnonneg | hneg
    · refine ⟨z.arg, ⟨hnonneg, hhi.trans (by linarith [Real.pi_pos])⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]

/-- Uniqueness of angular Fourier coefficients for continuous symmetric $2$-tensor fields:
if `tensorFourierA f n r = 0`, `tensorFourierB f n r = 0`, and `tensorFourierC f n r = 0` for all
`n : ℤ` and `r ≥ 0`, then `f = 0`. -/
theorem fourier_uniqueness_polarComp {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f)
    (hA : ∀ n : ℤ, ∀ r : ℝ, 0 ≤ r → tensorFourierA f n r = 0)
    (hB : ∀ n : ℤ, ∀ r : ℝ, 0 ≤ r → tensorFourierB f n r = 0)
    (hC : ∀ n : ℤ, ∀ r : ℝ, 0 ≤ r → tensorFourierC f n r = 0) :
    f = 0 := by
  funext x
  obtain ⟨β, hβ, hx_eq⟩ := eq_polarVec_of_norm (x := x)
  set r : ℝ := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcontA : ContinuousOn (fun α : ℝ ↦ (polarComp11 f α r : ℂ)) [[0, 2 * Real.pi]] :=
    (Complex.continuous_ofReal.comp ((compCLM ![0, 0]).continuous.comp
      (hf.comp (contDiff_polarVec.continuous.comp
        (continuous_id.prodMk continuous_const))))).continuousOn
  have hcontB : ContinuousOn (fun α : ℝ ↦ (polarComp12 f α r : ℂ)) [[0, 2 * Real.pi]] :=
    (Complex.continuous_ofReal.comp ((compCLM ![0, 1]).continuous.comp
      (hf.comp (contDiff_polarVec.continuous.comp
        (continuous_id.prodMk continuous_const))))).continuousOn
  have hcontC : ContinuousOn (fun α : ℝ ↦ (polarComp22 f α r : ℂ)) [[0, 2 * Real.pi]] :=
    (Complex.continuous_ofReal.comp ((compCLM ![1, 1]).continuous.comp
      (hf.comp (contDiff_polarVec.continuous.comp
        (continuous_id.prodMk continuous_const))))).continuousOn
  have h11 : polarComp11 f β r = 0 := by
    have heq := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq h2pi_pos hcontA
      (continuousOn_const (c := (0 : ℂ))) fun n ↦ by
        rw [← tensorFourierA_eq_fourierCoeffOn, hA n r hr, fourierCoeffOn_eq_integral]
        simp
    exact Complex.ofReal_eq_zero.mp (heq hβ)
  have h12 : polarComp12 f β r = 0 := by
    have heq := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq h2pi_pos hcontB
      (continuousOn_const (c := (0 : ℂ))) fun n ↦ by
        rw [← tensorFourierB_eq_fourierCoeffOn, hB n r hr, fourierCoeffOn_eq_integral]
        simp
    exact Complex.ofReal_eq_zero.mp (heq hβ)
  have h22 : polarComp22 f β r = 0 := by
    have heq := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq h2pi_pos hcontC
      (continuousOn_const (c := (0 : ℂ))) fun n ↦ by
        rw [← tensorFourierC_eq_fourierCoeffOn, hC n r hr, fourierCoeffOn_eq_integral]
        simp
    exact Complex.ofReal_eq_zero.mp (heq hβ)
  rw [hx_eq]
  refine SymmetricTensor.ext_comp fun idx ↦ ?_
  have hidx : idx = ![idx 0, idx 1] := by ext k; fin_cases k <;> rfl
  rw [hidx]
  rcases Fin.exists_fin_two.mp ⟨idx 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨idx 1, rfl⟩ with h1 | h1 <;> rw [h0, h1]
  · exact h11
  · exact h12
  · have hswap : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] := by
      ext k; fin_cases k <;> rfl
    rw [← hswap, SymmetricTensor.comp_perm]
    exact h12
  · exact h22

end PolarFourier

end Papers.arxiv_2502_05128
