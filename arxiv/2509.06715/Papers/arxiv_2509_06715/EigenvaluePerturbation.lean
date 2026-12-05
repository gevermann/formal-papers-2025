module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06715.AnalyticPerturbation
public import Papers.arxiv_2509_06715.Defs

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Eigenvalue Perturbation and Local Schur Stability (`arXiv:2509.06715`)

This module formalizes Lemma 3.1 (`lemma:perturbationrho` and its real-matrix restriction),
Theorem 1.1 (`thm:existence`), Corollary 1.1 (`corr1:existence`), and Corollary 1.2
(`corr2:existence`) from Banerjee and Chaudhury (`arXiv:2509.06715`, Sections 1 and 3.1).

## Main declarations

* `exists_analytic_eigenvalue_and_spectralRadiusC`: Lemma 3.1 (complex analytic branch) —
  perturbation of a simple dominant eigenvalue of an entrywise analytic matrix family `M(z)`,
  yielding an analytic branch `lam` near `0` with `lam'(0) = star v ⬝ᵥ (M'(0) *ᵥ u)` and
  `spectralRadiusC (M z) = ‖lam z‖` on a neighborhood of `0`.
* `exists_real_eigenvalue_and_hasDerivAt_spectralRadiusR`: real restriction of Lemma 3.1 — for
  real matrix families with a simple dominant positive eigenvalue `r₀ > 0`, `M_ℝ(t)` has
  real positive dominant eigenvalue `(lam t).re = (M_ℝ t).realSpectralRadius` on `(-T, T)`,
  differentiable at `0` with derivative `(star v ⬝ᵥ (M'(0) *ᵥ u)).re`.
* `exists_isSchurStable_opP_opR_of_pos_dotProduct`: Theorem 1.1 — local Schur stability of
  `P(t) = W (I - t B)` and `R(t) = I - W + (I + t B)⁻¹ (2 W - I)` for primitive
  row-stochastic `W` when `πᵀ B e > 0`.
* `exists_isSchurStable_opP_opR_of_mulVec_nonneg_ne_zero`: Corollary 1.1 — local Schur stability
  under `B e ≥ 0` and `B e ≠ 0`.
* `exists_isSchurStable_opP_opR_of_matNonneg_ne_zero`: Corollary 1.2 — local Schur stability
  under `B ≥ 0` and `B ≠ 0`.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex Filter Topology Polynomial
open scoped ContDiff

public section

section EigenvaluePerturbation

private lemma exists_analytic_eigenvalue_and_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℂ → Matrix ι ι ℂ} {lam₀ : ℂ} {v u : ι → ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) 0)
    (hlam₀_simple : (M 0).charpoly.rootMultiplicity lam₀ = 1)
    (hlam₀_dom : ∀ μ ∈ spectrum ℂ (M 0), μ ≠ lam₀ → ‖μ‖ < ‖lam₀‖)
    (hv : (M 0)ᵀ *ᵥ star v = lam₀ • star v) (hu : M 0 *ᵥ u = lam₀ • u)
    (hvu : star v ⬝ᵥ u = 1) :
    ∃ (r : ℝ) (lam : ℂ → ℂ), 0 < r ∧
      AnalyticAt ℂ lam 0 ∧
      AnalyticOnNhd ℂ lam (Metric.ball 0 r) ∧
      lam 0 = lam₀ ∧
      HasDerivAt lam
        (star v ⬝ᵥ ((Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0) *ᵥ u)) 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        spectralRadiusC (M z) = ‖lam z‖ ∧
        lam z ∈ spectrum ℂ (M z) ∧
        ∀ μ ∈ spectrum ℂ (M z), μ ≠ lam z → ‖μ‖ < ‖lam z‖ := by
  set M' : Matrix ι ι ℂ := Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0
  have hM_smooth : ∀ i j, ContDiffAt ℂ ⊤ (fun z ↦ M z i j) 0 :=
    fun i j ↦ (hM i j).contDiffAt
  have hM_deriv : HasDerivAt M M' 0 := hasDerivAt_matrix_iff_pi.mpr fun i j ↦
    (hM i j).differentiableAt.hasDerivAt
  let algCLM : ℂ →L[ℂ] (ι → ι → ℂ) :=
    (Algebra.linearMap ℂ (Matrix ι ι ℂ)).toContinuousLinearMap
  let F : ℂ × ℂ → ℂ := fun p ↦ (algebraMap ℂ (Matrix ι ι ℂ) p.2 - M p.1).det
  have hM_pi : ContDiffAt ℂ ⊤ (fun z i j ↦ M z i j) 0 := by
    rw [contDiffAt_pi]
    intro i
    rw [contDiffAt_pi]
    intro j
    exact hM_smooth i j
  have hF_cd : ContDiffAt ℂ ⊤ F (0, lam₀) := by
    have h1 : ContDiffAt ℂ ⊤ (fun p : ℂ × ℂ ↦ algCLM p.2) (0, lam₀) :=
      (algCLM.contDiff.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℂ ⊤ (fun p : ℂ × ℂ ↦ (fun i j ↦ M p.1 i j)) (0, lam₀) :=
      hM_pi.comp ((0 : ℂ), lam₀) contDiffAt_fst
    have hF_eq : F = fun p : ℂ × ℂ ↦ (Matrix.of (algCLM p.2 - fun i j ↦ M p.1 i j)).det := by
      ext p
      rfl
    rw [hF_eq]
    exact contDiff_det_pi.contDiffAt.comp ((0 : ℂ), lam₀) (h1.sub h2)
  set d₀ : ℂ := (M 0).charpoly.derivative.eval lam₀
  have hd₀_ne : d₀ ≠ 0 := derivative_eval_ne_zero_of_rootMultiplicity_eq_one hlam₀_simple
  have hF_right_deriv : HasDerivAt (fun w : ℂ ↦ F (0, w)) d₀ lam₀ := by
    have hpoly : (fun w : ℂ ↦ F (0, w)) = fun w ↦ (M 0).charpoly.eval w := by
      ext w
      exact (Matrix.eval_charpoly (M 0) w).symm
    rw [hpoly]
    exact (M 0).charpoly.hasDerivAt lam₀
  have hF_diff : DifferentiableAt ℂ F (0, lam₀) := hF_cd.differentiableAt (by simp)
  have hF_fderiv_inr : fderiv ℂ F (0, lam₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d₀ := by
    have h1 : HasFDerivAt (fun w : ℂ ↦ F (0, w))
        (fderiv ℂ F (0, lam₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) lam₀ :=
      hF_diff.hasFDerivAt.comp lam₀ (hasFDerivAt_prodMk_right (0 : ℂ) lam₀)
    have h2 : HasFDerivAt (fun w : ℂ ↦ F (0, w))
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d₀) lam₀ :=
      hF_right_deriv.hasFDerivAt
    exact h1.unique h2
  have h_inv : (fderiv ℂ F (0, lam₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hF_fderiv_inr]
    refine ⟨{ toFun := fun z ↦ z * d₀
              invFun := fun z ↦ z * d₀⁻¹
              left_inv := fun z ↦ by simp [mul_assoc, mul_inv_cancel₀ hd₀_ne]
              right_inv := fun z ↦ by simp [mul_assoc, inv_mul_cancel₀ hd₀_ne]
              map_add' := fun x y ↦ add_mul x y d₀
              map_smul' := fun c x ↦ by simp [smul_eq_mul, mul_assoc] }, ?_⟩
    exact ContinuousLinearMap.ext fun z ↦ by simp
  let lam : ℂ → ℂ := hF_cd.implicitFunction (by simp) h_inv
  have hlam_cd : ContDiffAt ℂ ⊤ lam 0 := hF_cd.contDiffAt_implicitFunction (by simp) h_inv
  have hlam_an : AnalyticAt ℂ lam 0 := hlam_cd.analyticAt
  have hlam0 : lam 0 = lam₀ := hF_cd.implicitFunction_apply_self (by simp) h_inv
  have hlam_diff0 : DifferentiableAt ℂ lam 0 := hlam_an.differentiableAt
  have hF0 : F (0, lam₀) = 0 := by
    have hev : F (0, lam₀) = (M 0).charpoly.eval lam₀ := (Matrix.eval_charpoly (M 0) lam₀).symm
    have hroot : (M 0).charpoly.eval lam₀ = 0 :=
      (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic (M 0)).ne_zero).mp (by omega)
    exact hev.trans hroot
  have hlam_ev : ∀ᶠ z in 𝓝 (0 : ℂ), F (z, lam z) = 0 := by
    filter_upwards [hF_cd.eventually_apply_implicitFunction (by simp) h_inv] with z hz
    exact hz.trans hF0
  have hlam_mem : ∀ᶠ z in 𝓝 (0 : ℂ), lam z ∈ spectrum ℂ (M z) := by
    filter_upwards [hlam_ev] with z hz
    rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not]
    have hev : F (z, lam z) = (M z).charpoly.eval (lam z) :=
      (Matrix.eval_charpoly (M z) (lam z)).symm
    exact hev.symm.trans hz
  have hlam_deriv : HasDerivAt lam (star v ⬝ᵥ (M' *ᵥ u)) 0 := by
    set lam' : ℂ := deriv lam 0
    have hlam'_deriv : HasDerivAt lam lam' 0 := hlam_diff0.hasDerivAt
    let A : ℂ → Matrix ι ι ℂ := fun z ↦ algebraMap ℂ (Matrix ι ι ℂ) (lam z) - M z
    have hA_deriv : HasDerivAt A (lam' • (1 : Matrix ι ι ℂ) - M') 0 := by
      refine hasDerivAt_matrix_iff_pi.mpr fun i j ↦ ?_
      have h1 : HasDerivAt (fun z ↦ (algebraMap ℂ (Matrix ι ι ℂ) (lam z)) i j)
          ((lam' • (1 : Matrix ι ι ℂ)) i j) 0 := by
        by_cases hij : i = j
        · subst hij
          have heq : (fun z ↦ (algebraMap ℂ (Matrix ι ι ℂ) (lam z)) i i) = lam := by
            ext z
            simp [Matrix.algebraMap_eq_diagonal]
          rw [heq]
          simpa using hlam'_deriv
        · have heq : (fun z ↦ (algebraMap ℂ (Matrix ι ι ℂ) (lam z)) i j) = fun _ ↦ 0 := by
            ext z
            simp [Matrix.algebraMap_eq_diagonal, hij]
          rw [heq]
          simpa [hij] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
      exact h1.fun_sub (hasDerivAt_matrix_iff_pi.mp hM_deriv i j)
    have hdet_deriv := hasDerivAt_det_of_hasDerivAt hA_deriv
    have hdet_ev : (fun z ↦ (A z).det) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := hlam_ev
    have hdet0 : HasDerivAt (fun z ↦ (A z).det) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hdet_ev
    have htr0 : ((A 0).adjugate * (lam' • (1 : Matrix ι ι ℂ) - M')).trace = 0 :=
      hdet_deriv.unique hdet0
    have hA0 : A 0 = algebraMap ℂ (Matrix ι ι ℂ) lam₀ - M 0 := by simp [A, hlam0]
    have hadj_eq := adjugate_eq_vecMulVec_of_rootMultiplicity_eq_one hlam₀_simple hv hu hvu
    rw [hA0, hadj_eq, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, sub_eq_zero] at htr0
    have htr_left : (Matrix.vecMulVec u (d₀ • star v)).trace = d₀ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : ι, u i * (d₀ * star v i) = d₀ * ∑ i : ι, star v i * u i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = d₀ * (star v ⬝ᵥ u) := rfl
        _ = d₀ := by rw [hvu, mul_one]
    have htr_right : (Matrix.vecMulVec u (d₀ • star v) * M').trace =
        d₀ * (star v ⬝ᵥ (M' *ᵥ u)) := by
      rw [Matrix.vecMulVec_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Matrix.vecMul,
        Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
      calc
        ∑ i : ι, u i * ∑ j : ι, (d₀ * star v j) * M' j i
          = d₀ * ∑ i : ι, ∑ j : ι, star v j * M' j i * u i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = d₀ * ∑ j : ι, ∑ i : ι, star v j * (M' j i * u i) := by
              rw [Finset.sum_comm]
              refine congrArg (d₀ * ·)
                (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
        _ = d₀ * ∑ j : ι, star v j * ∑ i : ι, M' j i * u i := by
              refine congrArg (d₀ * ·)
                (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm)
    rw [htr_left, htr_right, smul_eq_mul, mul_comm lam' d₀] at htr0
    have hlam'_eq : lam' = star v ⬝ᵥ (M' *ᵥ u) := mul_left_cancel₀ hd₀_ne htr0
    rwa [← hlam'_eq]
  have hM_cont : ContinuousAt M 0 := by
    change ContinuousAt (fun z i j ↦ M z i j) 0
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact (hM i j).continuousAt
  have hspec_ev := eventually_spectralRadiusC_eq_norm
    hM_cont hlam₀_simple hlam₀_dom hlam_an.continuousAt hlam0 hlam_mem
  have han_ev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ lam z := hlam_an.eventually_analyticAt
  obtain ⟨r, hr_pos, hr_all⟩ := Metric.mem_nhds_iff.mp (han_ev.and hspec_ev)
  exact ⟨r, lam, hr_pos, hlam_an, fun z hz ↦ (hr_all hz).1, hlam0, hlam_deriv,
    fun z hz ↦ (hr_all hz).2⟩

/-- Lemma 3.1 (`lemma:perturbationrho`, complex analytic branch): if `M : ℂ → Matrix ι ι ℂ` is
entrywise analytic at `0`, and `M 0` has a simple, dominant eigenvalue `lam₀` with left and right
eigenvectors `v` and `u` normalized by `star v ⬝ᵥ u = 1`, then there exist `r > 0` and an
eigenvalue branch `lam : ℂ → ℂ` analytic on `Metric.ball 0 r` (and hence at `0`) such that
`lam 0 = lam₀`, `lam'(0) = star v ⬝ᵥ (M'(0) *ᵥ u)`, and `ϱ(M(z)) = ‖lam(z)‖` for all
`z ∈ Metric.ball 0 r`. -/
theorem exists_analytic_eigenvalue_and_spectralRadiusC {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℂ → Matrix ι ι ℂ} {lam₀ : ℂ} {v u : ι → ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) 0)
    (hlam₀_simple : (M 0).charpoly.rootMultiplicity lam₀ = 1)
    (hlam₀_dom : ∀ μ ∈ spectrum ℂ (M 0), μ ≠ lam₀ → ‖μ‖ < ‖lam₀‖)
    (hv : (M 0)ᵀ *ᵥ star v = lam₀ • star v) (hu : M 0 *ᵥ u = lam₀ • u)
    (hvu : star v ⬝ᵥ u = 1) :
    ∃ (r : ℝ) (lam : ℂ → ℂ), 0 < r ∧
      AnalyticAt ℂ lam 0 ∧
      AnalyticOnNhd ℂ lam (Metric.ball 0 r) ∧
      lam 0 = lam₀ ∧
      HasDerivAt lam
        (star v ⬝ᵥ ((Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0) *ᵥ u)) 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        spectralRadiusC (M z) = ‖lam z‖ ∧ lam z ∈ spectrum ℂ (M z) := by
  obtain ⟨r, lam, hr_pos, hlam_an, hlam_on, hlam0, hlam_deriv, hr_spec⟩ :=
    exists_analytic_eigenvalue_and_dominant hM hlam₀_simple hlam₀_dom hv hu hvu
  exact ⟨r, lam, hr_pos, hlam_an, hlam_on, hlam0, hlam_deriv,
    fun z hz ↦ ⟨(hr_spec z hz).1, (hr_spec z hz).2.1⟩⟩

/-- Real restriction of Lemma 3.1: if `lam₀ = (r₀ : ℂ)` with `0 < r₀` and `M(t)` is the complex
lift `(M_ℝ t).map Complex.ofRealHom` for real `t` near `0`, then there exist `T > 0` and a
perturbation branch `lam : ℂ → ℂ` such that for all `t ∈ Set.Ioo (-T) T`, `lam t` is real and
strictly positive, `(M_ℝ t).realSpectralRadius = (lam t).re`, and
`t ↦ (M_ℝ t).realSpectralRadius` is differentiable at `0` with derivative
`(star v ⬝ᵥ (M'(0) *ᵥ u)).re`. -/
theorem exists_real_eigenvalue_and_hasDerivAt_spectralRadiusR {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ} {M_ℝ : ℝ → Matrix ι ι ℝ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) {v u : ι → ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) 0)
    (hM_real : ∀ᶠ t : ℝ in 𝓝 0, M (t : ℂ) = (M_ℝ t).map Complex.ofRealHom)
    (hlam₀_simple : (M 0).charpoly.rootMultiplicity (r₀ : ℂ) = 1)
    (hlam₀_dom : ∀ μ ∈ spectrum ℂ (M 0), μ ≠ (r₀ : ℂ) → ‖μ‖ < ‖(r₀ : ℂ)‖)
    (hv : (M 0)ᵀ *ᵥ star v = (r₀ : ℂ) • star v) (hu : M 0 *ᵥ u = (r₀ : ℂ) • u)
    (hvu : star v ⬝ᵥ u = 1) :
    ∃ (T : ℝ) (lam : ℂ → ℂ), 0 < T ∧
      (∀ t ∈ Set.Ioo (-T) T,
        (lam (t : ℂ)).im = 0 ∧ 0 < (lam (t : ℂ)).re ∧
        (M_ℝ t).realSpectralRadius = (lam (t : ℂ)).re) ∧
      HasDerivAt (fun t : ℝ ↦ (M_ℝ t).realSpectralRadius)
        (star v ⬝ᵥ ((Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0) *ᵥ u)).re 0 := by
  obtain ⟨r, lam, hr_pos, hlam_an, _, hlam0, hlam_deriv, hr_spec⟩ :=
    exists_analytic_eigenvalue_and_dominant hM hlam₀_simple hlam₀_dom hv hu hvu
  have hofReal_cont : ContinuousAt (fun t : ℝ ↦ (t : ℂ)) (0 : ℝ) :=
    Complex.continuous_ofReal.continuousAt
  have hlam_real_cont : ContinuousAt (fun t : ℝ ↦ lam (t : ℂ)) (0 : ℝ) :=
    ContinuousAt.comp (g := lam) (f := fun t : ℝ ↦ (t : ℂ)) (x := (0 : ℝ))
      (by simpa using hlam_an.continuousAt) hofReal_cont
  have hre_cont : ContinuousAt (fun t : ℝ ↦ (lam (t : ℂ)).re) (0 : ℝ) :=
    Complex.continuous_re.continuousAt.comp hlam_real_cont
  have hre0 : (fun t : ℝ ↦ (lam (t : ℂ)).re) 0 = r₀ := by simp [hlam0]
  have hre_pos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < (lam (t : ℂ)).re :=
    hre_cont.eventually (by rw [hre0]; exact lt_mem_nhds hr₀)
  have hball_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t : ℂ) ∈ Metric.ball (0 : ℂ) r :=
    hofReal_cont.eventually (Metric.ball_mem_nhds 0 hr_pos)
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (lam (t : ℂ)).im = 0 ∧ 0 < (lam (t : ℂ)).re ∧
      (M_ℝ t).realSpectralRadius = (lam (t : ℂ)).re := by
    filter_upwards [hM_real, hre_pos_ev, hball_ev] with t ht_real ht_re ht_ball
    obtain ⟨hspec_t, hmem_t, hdom_t⟩ := hr_spec (t : ℂ) ht_ball
    have hconj_mem : star (lam (t : ℂ)) ∈ spectrum ℂ (M (t : ℂ)) := by
      rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not]
        at hmem_t ⊢
      have hmap_char : (M (t : ℂ)).charpoly = (M_ℝ t).charpoly.map Complex.ofRealHom := by
        rw [ht_real]
        exact Matrix.charpoly_map (M_ℝ t) Complex.ofRealHom
      rw [hmap_char, Polynomial.eval_map] at hmem_t ⊢
      have hconj := congrArg (starRingEnd ℂ) hmem_t
      rw [Polynomial.hom_eval₂, map_zero] at hconj
      have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
        ext x
        exact Complex.conj_ofReal x
      rwa [hcomp] at hconj
    have hconj_eq : star (lam (t : ℂ)) = lam (t : ℂ) := by
      by_contra hne
      have hlt := hdom_t (star (lam (t : ℂ))) hconj_mem hne
      rw [norm_star] at hlt
      exact lt_irrefl _ hlt
    have him0 : (lam (t : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj_eq
    have hnorm_eq : ‖lam (t : ℂ)‖ = (lam (t : ℂ)).re := by
      rw [Complex.norm_def, Complex.normSq_apply, him0, mul_zero, add_zero]
      exact Real.sqrt_mul_self (le_of_lt ht_re)
    refine ⟨him0, ht_re, ?_⟩
    rw [← spectralRadiusC_map_ofReal (M_ℝ t), ← ht_real, hspec_t, hnorm_eq]
  obtain ⟨T, hT_pos, hT_sub⟩ := Metric.mem_nhds_iff.mp hev
  have hreal_deriv :
      HasDerivAt (fun t : ℝ ↦ (lam (t : ℂ)).re)
        (star v ⬝ᵥ ((Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0) *ᵥ u)).re 0 := by
    simpa using hlam_deriv.real_of_complex
  have hspec_deriv :
      HasDerivAt (fun t : ℝ ↦ (M_ℝ t).realSpectralRadius)
        (star v ⬝ᵥ ((Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0) *ᵥ u)).re 0 := by
    refine hreal_deriv.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    exact ht.2.2
  refine ⟨T, lam, hT_pos, fun t ht ↦ hT_sub ?_, hspec_deriv⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ht

end EigenvaluePerturbation

section ExistenceTheorem

private lemma exists_lt_one_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf0 : f 0 = 1) (hd : HasDerivAt f d 0) (hd_neg : d < 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioo 0 T, f t < 1 := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 d) := by
    simpa using hd.tendsto_slope_zero
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (f t - f 0) < 0 :=
    htend.eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨T, hT_pos, hT_ball⟩ := hev
  refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < T := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hne : t ≠ 0 := ne_of_gt ht.1
  have hslope := hT_ball hdist hne
  rw [smul_eq_mul, hf0] at hslope
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht.1
  have hsub : f t - 1 < 0 :=
    ((mul_neg_iff.mp hslope).resolve_right (fun h ↦ not_lt.mpr (le_of_lt hinv_pos) h.1)).2
  linarith

/-- Theorem 1.1 (`thm:existence`, `arXiv:2509.06715`): if `W` is primitive and row-stochastic,
and `B` satisfies `πᵀ B e > 0` where `π` is the normalized left Perron eigenvector of `W`, then
there exists `T > 0` such that `I + t B` is invertible and both `P(t) = W (I - t B)` and
`R(t) = I - W + (I + t B)⁻¹ (2 W - I)` are Schur stable for all `0 < t < T`. -/
theorem exists_isSchurStable_opP_opR_of_pos_dotProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W B : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB : 0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (B *ᵥ (1 : ι → ℝ))) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioo 0 T,
      IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  set π : ι → ℝ := leftPerronVec hPrim.isIrreducible hStoch
  have hπW : Wᵀ *ᵥ π = π := transpose_mulVec_leftPerronVec hPrim.isIrreducible hStoch
  have hπ1 : π ⬝ᵥ (1 : ι → ℝ) = 1 := dotProduct_leftPerronVec_one hPrim.isIrreducible hStoch
  have hWe : W *ᵥ (1 : ι → ℝ) = 1 := by
    simpa using (Matrix.mem_rowStochastic.mp hStoch).2
  set Wℂ : Matrix ι ι ℂ := W.map Complex.ofRealHom
  set Bℂ : Matrix ι ι ℂ := B.map Complex.ofRealHom
  let v : ι → ℂ := fun i ↦ (π i : ℂ)
  let u : ι → ℂ := (1 : ι → ℂ)
  have hv_star : star v = v := by
    ext i
    simp [v]
  have hv_eig : Wℂᵀ *ᵥ star v = (1 : ℂ) • star v := by
    rw [hv_star]
    ext i
    have hi := congrFun hπW i
    simpa [Wℂ, v, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal hi
  have hu_eig : Wℂ *ᵥ u = (1 : ℂ) • u := by
    ext i
    have hi := congrFun hWe i
    simpa [Wℂ, u, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal hi
  have hvu : star v ⬝ᵥ u = 1 := by
    rw [hv_star]
    simpa [v, u, dotProduct] using congrArg Complex.ofReal hπ1
  have hWe' : W *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : ι ↦ (1 : ℝ)) := by
    rw [one_smul]
    exact hWe
  have h1_simple : Wℂ.charpoly.rootMultiplicity (1 : ℂ) = 1 := by
    have hR : W.charpoly.rootMultiplicity (1 : ℝ) = 1 :=
      hPrim.isIrreducible.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hWe'
    have hmap_char : Wℂ.charpoly = W.charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map W Complex.ofRealHom
    have hrmap := Polynomial.eq_rootMultiplicity_map (p := W.charpoly)
      Complex.ofRealHom.injective (1 : ℝ)
    rw [map_one] at hrmap
    rw [hmap_char, ← hrmap]
    exact hR
  have h1_dom : ∀ μ ∈ spectrum ℂ Wℂ, μ ≠ (1 : ℂ) → ‖μ‖ < ‖(1 : ℂ)‖ := by
    intro μ hμ hμ1
    have hW_eq : Wℂ = W.map (↑) := rfl
    rw [hW_eq] at hμ
    simpa using hPrim.norm_lt_of_mem_spectrum (fun _ ↦ zero_lt_one) hWe' hμ hμ1
  have hP0 : opPC W B 0 = Wℂ := opPC_zero W B
  have hR0 : opRC W B 0 = Wℂ := opRC_zero W B
  obtain ⟨r_R, hrR_pos, hrR_unit, _, _, hrR_deriv⟩ :=
    exists_ball_opRC_analyticOnNhd_and_hasDerivAt W B
  have hP'_eq : (Matrix.of fun i j ↦ deriv (fun z ↦ opPC W B z i j) 0) = -(Wℂ * Bℂ) := by
    ext i j
    exact (hasDerivAt_matrix_iff_pi.mp (hasDerivAt_opPC W B 0) i j).deriv
  have hR'_eq : (Matrix.of fun i j ↦ deriv (fun z ↦ opRC W B z i j) 0) =
      -Bℂ * (2 • Wℂ - 1) := by
    ext i j
    exact (hasDerivAt_matrix_iff_pi.mp hrR_deriv i j).deriv
  obtain ⟨_, _, _, _, hP_spec_deriv⟩ :=
    exists_real_eigenvalue_and_hasDerivAt_spectralRadiusR (M := opPC W B)
      (M_ℝ := opP W B) zero_lt_one (v := v) (u := u)
      (analyticAt_opPC_entry W B 0)
      (Filter.Eventually.of_forall fun t ↦ opPC_ofReal W B t)
      (by simpa [hP0] using h1_simple)
      (by simpa [hP0] using h1_dom)
      (by simpa [hP0] using hv_eig)
      (by simpa [hP0] using hu_eig)
      hvu
  rw [hP'_eq] at hP_spec_deriv
  obtain ⟨_, _, _, _, hR_spec_deriv⟩ :=
    exists_real_eigenvalue_and_hasDerivAt_spectralRadiusR (M := opRC W B)
      (M_ℝ := opR W B) zero_lt_one (v := v) (u := u)
      (analyticAt_opRC_zero_entry W B)
      (Filter.Eventually.of_forall fun t ↦ opRC_ofReal W B t)
      (by simpa [hR0] using h1_simple)
      (by simpa [hR0] using h1_dom)
      (by simpa [hR0] using hv_eig)
      (by simpa [hR0] using hu_eig)
      hvu
  rw [hR'_eq] at hR_spec_deriv
  have hP_slope_neg : (star v ⬝ᵥ (-(Wℂ * Bℂ) *ᵥ u)).re < 0 := by
    have hdot : star v ⬝ᵥ (-(Wℂ * Bℂ) *ᵥ u) = -((π ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) : ℝ) : ℂ) := by
      have hvec : (-(Wℂ * Bℂ)) *ᵥ u = fun i ↦ -(((W * B) *ᵥ (1 : ι → ℝ)) i : ℂ) := by
        ext i
        simp [Wℂ, Bℂ, u, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hvec, hv_star]
      have hWB : π ⬝ᵥ ((W * B) *ᵥ (1 : ι → ℝ)) = π ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum,
          Pi.one_apply, mul_one]
        have hj : ∀ i : ι, ∑ x : ι, W x i * π x = π i := fun i ↦ by
          simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hπW i
        calc
          ∑ x : ι, ∑ j : ι, ∑ i : ι, π x * (W x i * B i j)
            = ∑ x : ι, ∑ i : ι, ∑ j : ι, π x * (W x i * B i j) :=
                Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          _ = ∑ i : ι, ∑ x : ι, ∑ j : ι, π x * (W x i * B i j) := Finset.sum_comm
          _ = ∑ i : ι, ∑ j : ι, (∑ x : ι, W x i * π x) * B i j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ = ∑ i : ι, ∑ j : ι, π i * B i j := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hj i]
      rw [← hWB]
      simp [v, dotProduct]
    rw [hdot, Complex.neg_re, Complex.ofReal_re]
    linarith
  have hR_slope_neg : (star v ⬝ᵥ ((-Bℂ * (2 • Wℂ - 1)) *ᵥ u)).re < 0 := by
    have h2WC : (2 • Wℂ - 1) *ᵥ u = u := by
      ext i
      have hi := congrFun hu_eig i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, one_smul] at hi ⊢
      rw [hi]
      ring
    have hdot : star v ⬝ᵥ ((-Bℂ * (2 • Wℂ - 1)) *ᵥ u) =
        -((π ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, h2WC, hv_star]
      have hvec : (-Bℂ) *ᵥ u = fun i ↦ -((B *ᵥ (1 : ι → ℝ)) i : ℂ) := by
        ext i
        simp [Bℂ, u, Matrix.mulVec, dotProduct]
      rw [hvec]
      simp [v, dotProduct]
    rw [hdot, Complex.neg_re, Complex.ofReal_re]
    linarith
  have hP0_rho : (opP W B 0).realSpectralRadius = 1 := by
    rw [opP_zero, realSpectralRadius_rowStochastic hStoch]
  have hR0_rho : (opR W B 0).realSpectralRadius = 1 := by
    rw [opR_zero, realSpectralRadius_rowStochastic hStoch]
  obtain ⟨T_P, hTP_pos, hTP⟩ := exists_lt_one_of_hasDerivAt_neg hP0_rho hP_spec_deriv hP_slope_neg
  obtain ⟨T_R, hTR_pos, hTR⟩ := exists_lt_one_of_hasDerivAt_neg hR0_rho hR_spec_deriv hR_slope_neg
  refine ⟨min r_R (min T_P T_R), lt_min hrR_pos (lt_min hTP_pos hTR_pos), fun t ht ↦ ?_⟩
  have ht_rR : t < r_R := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_TP : t < T_P := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_TR : t < T_R := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨?_,
    (isSchurStable_iff_realSpectralRadius_lt_one _).mpr (hTP t ⟨ht.1, ht_TP⟩),
    (isSchurStable_iff_realSpectralRadius_lt_one _).mpr (hTR t ⟨ht.1, ht_TR⟩)⟩
  have hball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r_R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
    exact ht_rR
  have hunitC : IsUnit (1 + (t : ℂ) • Bℂ) := hrR_unit (t : ℂ) hball
  have hdetC : ((1 + (t : ℂ) • Bℂ)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunitC)
  have hmap : 1 + (t : ℂ) • Bℂ = Complex.ofRealHom.mapMatrix (1 + t • B) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Bℂ, smul_eq_mul]
    split_ifs <;> simp
  rw [hmap, ← Complex.ofRealHom.map_det] at hdetC
  have hdetR : (1 + t • B).det ≠ 0 := fun hd ↦ hdetC (by simp [hd])
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetR)

/-- Corollary 1.1 (`corr1:existence`, `arXiv:2509.06715`): if `W` is primitive and row-stochastic,
and `B` satisfies `B e ≥ 0` and `B e ≠ 0`, then there exists `T > 0` such that `I + t B` is
invertible and both `P(t)` and `R(t)` are Schur stable for all `0 < t < T`. -/
theorem exists_isSchurStable_opP_opR_of_mulVec_nonneg_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W B : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB_nn : VecNonneg (B *ᵥ (1 : ι → ℝ))) (hB_ne : B *ᵥ (1 : ι → ℝ) ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioo 0 T,
      IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hB_ne
  have _ : Nonempty ι := ⟨i₀⟩
  have hB_nn' := vecNonneg_iff.mp hB_nn
  have hpos : 0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) := by
    have hi₀_pos : 0 < (B *ᵥ (1 : ι → ℝ)) i₀ :=
      lt_of_le_of_ne (hB_nn' i₀) (Ne.symm hi₀)
    simp only [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (le_of_lt (leftPerronVec_pos hPrim.isIrreducible hStoch i)) (hB_nn' i)
    · exact mul_pos (leftPerronVec_pos hPrim.isIrreducible hStoch i₀) hi₀_pos
  exact exists_isSchurStable_opP_opR_of_pos_dotProduct hPrim hStoch hpos

/-- Corollary 1.2 (`corr2:existence`, `arXiv:2509.06715`): if `W` is primitive and row-stochastic,
and `B ≥ 0` with `B ≠ 0`, then there exists `T > 0` such that `I + t B` is invertible and both
`P(t)` and `R(t)` are Schur stable for all `0 < t < T`. -/
theorem exists_isSchurStable_opP_opR_of_matNonneg_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W B : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB_nn : MatNonneg B) (hB_ne : B ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioo 0 T,
      IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  have hB_nn' := matNonneg_iff.mp hB_nn
  have hBe_nn : VecNonneg (B *ᵥ (1 : ι → ℝ)) := vecNonneg_iff.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ hB_nn' i j
  have hBe_ne : B *ᵥ (1 : ι → ℝ) ≠ 0 := by
    intro h0
    apply hB_ne
    ext i j
    have hi : ∑ k : ι, B i k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun h0 i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hB_nn' i k)).mp hi j (Finset.mem_univ j)
  exact exists_isSchurStable_opP_opR_of_mulVec_nonneg_ne_zero hPrim hStoch hBe_nn hBe_ne

end ExistenceTheorem

end

end Papers.arxiv_2509_06715
