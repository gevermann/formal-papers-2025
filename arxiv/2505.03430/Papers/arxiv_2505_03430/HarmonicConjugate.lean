module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Chul Kim, Habin Yim, "Exact solutions
   of fluid equations on a sphere", arXiv:2505.03430, https://arxiv.org/abs/2505.03430v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sun-Chul Kim and Habin Yim,
"Exact solutions of fluid equations on a sphere", arXiv:2505.03430 (v1),
https://arxiv.org/abs/2505.03430v1. Original paper copyright (c) 2025 Sun-Chul Kim and Habin Yim,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_03430/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Harmonic Conjugate on the Complex Plane

This module constructs an explicit global harmonic conjugate `v : ℂ → ℝ` for any globally
harmonic real-valued function `u : ℂ → ℝ` (`InnerProductSpace.HarmonicOnNhd u Set.univ`),
proving the Cauchy–Riemann equations via differentiation under the integral sign and the
vanishing Laplacian `Δ u = ∂_x² u + ∂_y² u = 0`, and deducing the existence of an entire
holomorphic function `W : ℂ → ℂ` with `(W z).re = u z` together with the complex-derivative
formulas in terms of the real partial derivatives of `u`.

## Main declarations

* `Papers.arxiv_2505_03430.harmonicConjugate`: explicit harmonic conjugate
  `v(x + i y) = ∫_0^y ∂_x u(x + i t) dt - ∫_0^x ∂_y u(s) ds` constructed by line integration
  from `0`.
* `Papers.arxiv_2505_03430.harmonicConjugate_apply`,
  `Papers.arxiv_2505_03430.harmonicConjugate_zero`: unfolding and normalization `v 0 = 0`.
* `Papers.arxiv_2505_03430.differentiable_harmonicConjugate_of_harmonicOnNhd_univ`,
  `Papers.arxiv_2505_03430.fderiv_harmonicConjugate_one`,
  `Papers.arxiv_2505_03430.fderiv_harmonicConjugate_I`: real differentiability and the
  Cauchy–Riemann identities `∂_x v z = -∂_y u z` and `∂_y v z = ∂_x u z` on `ℂ`.
* `Papers.arxiv_2505_03430.differentiable_harmonicCompletion_of_harmonicOnNhd_univ`,
  `Papers.arxiv_2505_03430.exists_differentiable_re_eq_of_harmonicOnNhd_univ`: global
  holomorphicity of `z ↦ u z + i v z` and existence of an entire function `W : ℂ → ℂ`
  satisfying `(W z).re = u z` for all `z : ℂ`.
* `Papers.arxiv_2505_03430.deriv_eq_of_differentiable_re_eq`,
  `Papers.arxiv_2505_03430.norm_deriv_sq_eq_grad_sq_of_re_eq`: complex derivative formula
  `deriv W z = ∂_x u z - i ∂_y u z` and squared modulus identity
  `‖deriv W z‖ ^ 2 = (∂_x u z) ^ 2 + (∂_y u z) ^ 2` whenever `Differentiable ℂ W` and
  `∀ z, (W z).re = u z`.

## Source correspondence

* `main.tex` (`arXiv:2505.03430v1`), Section 3, lines 213–215:
  *"Since ω is harmonic in χ and φ, there exists a complex analytic function W(z) = W(χ + i φ)
  such that ω = Re[W(z)]"*:
  `harmonicConjugate`, `fderiv_harmonicConjugate_one`, `fderiv_harmonicConjugate_I`,
  `exists_differentiable_re_eq_of_harmonicOnNhd_univ`, `deriv_eq_of_differentiable_re_eq`,
  `norm_deriv_sq_eq_grad_sq_of_re_eq`.
-/

@[expose] public section

open Complex InnerProductSpace Laplacian MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2505_03430

/-! ### Explicit Line-Integral Harmonic Conjugate on `ℂ` -/

/-- Explicit harmonic conjugate of `u : ℂ → ℝ` normalized at `0`, defined by line integration
`v(x + i y) = ∫_0^y ∂_x u(x + i t) dt - ∫_0^x ∂_y u(s) ds`. -/
noncomputable def harmonicConjugate (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..z.im, fderiv ℝ u ((z.re : ℂ) + (t : ℂ) * Complex.I) 1) -
    ∫ s in (0 : ℝ)..z.re, fderiv ℝ u (s : ℂ) Complex.I

theorem harmonicConjugate_apply (u : ℂ → ℝ) (z : ℂ) :
    harmonicConjugate u z =
      (∫ t in (0 : ℝ)..z.im, fderiv ℝ u ((z.re : ℂ) + (t : ℂ) * Complex.I) 1) -
        ∫ s in (0 : ℝ)..z.re, fderiv ℝ u (s : ℂ) Complex.I := rfl

@[simp] theorem harmonicConjugate_zero (u : ℂ → ℝ) :
    harmonicConjugate u 0 = 0 := by
  simp [harmonicConjugate]

private lemma hasDerivAt_ofReal_add_const (x : ℝ) (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) + c) 1 x := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).add_const c

private lemma hasDerivAt_const_add_ofReal_mul_I (c : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + (t : ℂ) * Complex.I) Complex.I y := by
  simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).mul_const Complex.I).const_add c

private lemma contDiff_of_harmonicOnNhd_univ {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) : ContDiff ℝ 2 u :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (hu z (mem_univ z)).1

private lemma sndFDeriv_one_one_eq_neg_I_I {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ u) z 1 1 = -(fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) := by
  have hlap0 : Δ u z = 0 := (hu z (mem_univ z)).2.self_of_nhds
  rw [congr_fun (laplacian_eq_iteratedFDeriv_complexPlane u) z,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at hlap0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlap0
  linarith

private lemma sndFDeriv_I_one_eq_one_I {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ u) z Complex.I 1 = fderiv ℝ (fderiv ℝ u) z 1 Complex.I :=
  (hu z (mem_univ z)).1.isSymmSndFDerivAt (by simp) Complex.I 1

/-! ### Real Regularity and Cauchy–Riemann Equations -/

/-- If `u : ℂ → ℝ` is globally harmonic, its explicit line-integral conjugate
`harmonicConjugate u` is `ℝ`-differentiable everywhere on `ℂ`. -/
theorem differentiable_harmonicConjugate_of_harmonicOnNhd_univ {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) :
    Differentiable ℝ (harmonicConjugate u) := by
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_of_harmonicOnNhd_univ hu).fderiv_right (m := 1) le_rfl
  have hmap_scaled : ContDiff ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 : ℂ) + ((q.2 * q.1.2 : ℝ) : ℂ) * Complex.I) := by
    have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ ((q.2 * q.1.2 : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).mul
        contDiff_const
    exact h1.add h2
  have h_integrand_c1 : ContDiff ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦
        fderiv ℝ u ((q.1.1 : ℂ) + ((q.2 * q.1.2 : ℝ) : ℂ) * Complex.I) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp (hfderiv_c1.comp hmap_scaled)
  have h_unit_c1 : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦
        p.2 * ∫ s in (0 : ℝ)..1,
          fderiv ℝ u ((p.1 : ℂ) + ((s * p.2 : ℝ) : ℂ) * Complex.I) 1) :=
    contDiff_snd.mul (h_integrand_c1.parametric_intervalIntegral (n := 1))
  have h_rescale : ∀ x y : ℝ,
      y * (∫ s in (0 : ℝ)..1, fderiv ℝ u ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I) 1) =
        ∫ t in (0 : ℝ)..y, fderiv ℝ u ((x : ℂ) + (t : ℂ) * Complex.I) 1 := by
    intro x y
    let g : ℝ → ℝ := fun t ↦ fderiv ℝ u ((x : ℂ) + (t : ℂ) * Complex.I) 1
    have hg_cont : Continuous g := by
      have hmap : Continuous (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous).comp
        (hfderiv_c1.continuous.comp hmap)
    let φ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..(s * y), g t
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (g (s * y) * y) s := fun s ↦ by
      have hftc : HasDerivAt (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, g t) (g (s * y)) (s * y) :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (s * y))
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      simpa [φ, Function.comp_def] using hftc.comp s ((hasDerivAt_id s).mul_const y)
    have hφ_int : IntervalIntegrable (fun s ↦ g (s * y) * y) volume 0 1 :=
      ((hg_cont.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable
        0 1
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s) hφ_int
    rw [intervalIntegral.integral_mul_const] at hftc2
    have hφ1 : φ 1 = ∫ t in (0 : ℝ)..y, g t := by simp [φ]
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ1, hφ0, sub_zero] at hftc2
    linarith
  have h_rect_diff : Differentiable ℝ
      (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, fderiv ℝ u ((p.1 : ℂ) + (t : ℂ) * Complex.I) 1) := by
    have heq :
        (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, fderiv ℝ u ((p.1 : ℂ) + (t : ℂ) * Complex.I) 1) =
        fun p : ℝ × ℝ ↦
          p.2 * ∫ s in (0 : ℝ)..1,
            fderiv ℝ u ((p.1 : ℂ) + ((s * p.2 : ℝ) : ℂ) * Complex.I) 1 :=
      funext fun p ↦ (h_rescale p.1 p.2).symm
    rw [heq]
    exact h_unit_c1.differentiable one_ne_zero
  have h_base_diff : Differentiable ℝ
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, fderiv ℝ u (s : ℂ) Complex.I) := by
    intro x
    let h : ℝ → ℝ := fun s ↦ fderiv ℝ u (s : ℂ) Complex.I
    have hh_cont : Continuous h :=
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous).comp
        (hfderiv_c1.continuous.comp Complex.ofRealCLM.continuous)
    exact (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt).differentiableAt
  intro z
  have hpair : DifferentiableAt ℝ (fun w : ℂ ↦ (w.re, w.im)) z :=
    Complex.reCLM.differentiableAt.prodMk Complex.imCLM.differentiableAt
  change DifferentiableAt ℝ
    ((fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, fderiv ℝ u ((p.1 : ℂ) + (t : ℂ) * Complex.I) 1) ∘
        (fun w : ℂ ↦ (w.re, w.im)) -
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, fderiv ℝ u (s : ℂ) Complex.I) ∘ reCLM) z
  exact (h_rect_diff.differentiableAt.comp z hpair).sub
    (h_base_diff.differentiableAt.comp z Complex.reCLM.differentiableAt)

/-- First Cauchy–Riemann equation for `harmonicConjugate u`:
`∂_x v(z) = -∂_y u(z)` for every `z : ℂ`. -/
theorem fderiv_harmonicConjugate_one {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) (z : ℂ) :
    fderiv ℝ (harmonicConjugate u) z 1 = -(fderiv ℝ u z Complex.I) := by
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_of_harmonicOnNhd_univ hu).fderiv_right (m := 1) le_rfl
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ u) :=
    hfderiv_c1.differentiable one_ne_zero
  have hv_diff : DifferentiableAt ℝ (harmonicConjugate u) z :=
    differentiable_harmonicConjugate_of_harmonicOnNhd_univ hu z
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hz_eq : (x : ℂ) + (y : ℂ) * Complex.I = z := Complex.re_add_im z
  have h_chain : HasDerivAt
      (fun s : ℝ ↦ harmonicConjugate u ((s : ℂ) + (y : ℂ) * Complex.I))
      (fderiv ℝ (harmonicConjugate u) z 1) x := by
    have hv_at : HasFDerivAt (harmonicConjugate u) (fderiv ℝ (harmonicConjugate u) z)
        ((x : ℂ) + (y : ℂ) * Complex.I) := hz_eq.symm ▸ hv_diff.hasFDerivAt
    have hd := hv_at.comp_hasDerivAt x (hasDerivAt_ofReal_add_const x ((y : ℂ) * Complex.I))
    simpa [x, y, Function.comp_def] using hd
  let F : ℝ → ℝ → ℝ := fun s t ↦ fderiv ℝ u ((s : ℂ) + (t : ℂ) * Complex.I) 1
  have hF_c1 : ContDiff ℝ 1 (Function.uncurry F) := by
    have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp (hfderiv_c1.comp hmap)
  have hF_deriv_s : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ F s t)
      (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) 1 1) x := fun t ↦ by
    have hd := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp
      ((x : ℂ) + (t : ℂ) * Complex.I)
      (hfderiv_diff ((x : ℂ) + (t : ℂ) * Complex.I)).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_ofReal_add_const x ((t : ℂ) * Complex.I))
    simpa [F, Function.comp_def] using hd
  have h_leibniz_raw : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..y, F s t)
      ((∫ t in (0 : ℝ)..y, fderiv ℝ (fun s : ℝ ↦ F s t) x) 1) x :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      hF_c1.contDiffOn).hasDerivAt
  have h_fderiv_int :
      IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F s t) x) volume 0 y := by
    have hcont_t : Continuous (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F s t) x) := by
      have hfn : (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F s t) x) =
          fun t : ℝ ↦
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) 1 1)) := by
        ext t
        simp [(hF_deriv_s t).deriv]
      rw [hfn]
      have hmap : Continuous (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      have hcont_val : Continuous
          (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) 1 1) := by
        have hc2 : Continuous (fderiv ℝ (fderiv ℝ u)) := hfderiv_c1.continuous_fderiv one_ne_zero
        have hev : Continuous (fun A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ ↦ A 1 1) := by fun_prop
        exact hev.comp (hc2.comp hmap)
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hcont_val
    exact hcont_t.intervalIntegrable 0 y
  have h_eval_comm : (∫ t in (0 : ℝ)..y, fderiv ℝ (fun s : ℝ ↦ F s t) x) 1 =
      ∫ t in (0 : ℝ)..y,
        -(fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I Complex.I) := by
    change ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
      (∫ t in (0 : ℝ)..y, fderiv ℝ (fun s : ℝ ↦ F s t) x) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm h_fderiv_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [(hF_deriv_s t).deriv, sndFDeriv_one_one_eq_neg_I_I hu]
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ u ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I Complex.I) t := fun t ↦ by
    have hd := ((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp
      ((x : ℂ) + (t : ℂ) * Complex.I)
      (hfderiv_diff ((x : ℂ) + (t : ℂ) * Complex.I)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_const_add_ofReal_mul_I (x : ℂ) t)
    simpa [ψ, Function.comp_def] using hd
  have hψ'_int : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I Complex.I)
      volume 0 y := by
    have hmap : Continuous (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    have hc2 : Continuous (fderiv ℝ (fderiv ℝ u)) := hfderiv_c1.continuous_fderiv one_ne_zero
    have hev : Continuous (fun A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ ↦ A Complex.I Complex.I) := by fun_prop
    exact (hev.comp (hc2.comp hmap)).intervalIntegrable 0 y
  have hftc_y : ∫ t in (0 : ℝ)..y,
      -(fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I Complex.I) =
        -(fderiv ℝ u z Complex.I - fderiv ℝ u (x : ℂ) Complex.I) := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t) hψ'_int]
    simp [ψ, hz_eq]
  have h_base_deriv : HasDerivAt
      (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, fderiv ℝ u (r : ℂ) Complex.I)
      (fderiv ℝ u (x : ℂ) Complex.I) x := by
    let h : ℝ → ℝ := fun r ↦ fderiv ℝ u (r : ℂ) Complex.I
    have hh_cont : Continuous h :=
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous).comp
        (hfderiv_c1.continuous.comp Complex.ofRealCLM.continuous)
    exact intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have h_sub : HasDerivAt
      (fun s : ℝ ↦ harmonicConjugate u ((s : ℂ) + (y : ℂ) * Complex.I))
      (-(fderiv ℝ u z Complex.I)) x := by
    have heq : (fun s : ℝ ↦ harmonicConjugate u ((s : ℂ) + (y : ℂ) * Complex.I)) =
        fun s : ℝ ↦
          (∫ t in (0 : ℝ)..y, F s t) - ∫ r in (0 : ℝ)..s, fderiv ℝ u (r : ℂ) Complex.I := by
      ext s
      simp [harmonicConjugate_apply, F]
    rw [heq]
    have h1 := h_leibniz_raw
    rw [h_eval_comm, hftc_y] at h1
    convert h1.sub h_base_deriv using 1
    ring
  exact h_chain.unique h_sub

/-- Second Cauchy–Riemann equation for `harmonicConjugate u`:
`∂_y v(z) = ∂_x u(z)` for every `z : ℂ`. -/
theorem fderiv_harmonicConjugate_I {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) (z : ℂ) :
    fderiv ℝ (harmonicConjugate u) z Complex.I = fderiv ℝ u z 1 := by
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_of_harmonicOnNhd_univ hu).fderiv_right (m := 1) le_rfl
  have hv_diff : DifferentiableAt ℝ (harmonicConjugate u) z :=
    differentiable_harmonicConjugate_of_harmonicOnNhd_univ hu z
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hz_eq : (x : ℂ) + (y : ℂ) * Complex.I = z := Complex.re_add_im z
  have h_chain : HasDerivAt
      (fun t : ℝ ↦ harmonicConjugate u ((x : ℂ) + (t : ℂ) * Complex.I))
      (fderiv ℝ (harmonicConjugate u) z Complex.I) y := by
    have hv_at : HasFDerivAt (harmonicConjugate u) (fderiv ℝ (harmonicConjugate u) z)
        ((x : ℂ) + (y : ℂ) * Complex.I) := hz_eq.symm ▸ hv_diff.hasFDerivAt
    have hd := hv_at.comp_hasDerivAt y (hasDerivAt_const_add_ofReal_mul_I (x : ℂ) y)
    simpa [x, y, Function.comp_def] using hd
  let g : ℝ → ℝ := fun τ ↦ fderiv ℝ u ((x : ℂ) + (τ : ℂ) * Complex.I) 1
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous).comp
      (hfderiv_c1.continuous.comp hmap)
  have h_ftc : HasDerivAt
      (fun t : ℝ ↦ harmonicConjugate u ((x : ℂ) + (t : ℂ) * Complex.I))
      (fderiv ℝ u z 1) y := by
    have heq : (fun t : ℝ ↦ harmonicConjugate u ((x : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (∫ τ in (0 : ℝ)..t, g τ) - ∫ s in (0 : ℝ)..x, fderiv ℝ u (s : ℂ) Complex.I := by
      ext t
      simp [harmonicConjugate_apply, g]
    rw [heq]
    have hd := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 y)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).sub_const
        (∫ s in (0 : ℝ)..x, fderiv ℝ u (s : ℂ) Complex.I)
    simpa [g, hz_eq] using hd
  exact h_chain.unique h_ftc

/-! ### Global Holomorphic Lift and Complex Derivative Formulas -/

/-- For any globally harmonic function `u : ℂ → ℝ`, the complex completion
`z ↦ (u z : ℂ) + (harmonicConjugate u z : ℂ) * Complex.I` is entire (`Differentiable ℂ`). -/
theorem differentiable_harmonicCompletion_of_harmonicOnNhd_univ {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) :
    Differentiable ℂ (fun z : ℂ ↦ (u z : ℂ) + (harmonicConjugate u z : ℂ) * Complex.I) := by
  have hu_diff : Differentiable ℝ u :=
    (contDiff_of_harmonicOnNhd_univ hu).differentiable two_ne_zero
  have hv_diff : Differentiable ℝ (harmonicConjugate u) :=
    differentiable_harmonicConjugate_of_harmonicOnNhd_univ hu
  let W : ℂ → ℂ := fun z ↦ (u z : ℂ) + (harmonicConjugate u z : ℂ) * Complex.I
  intro z
  have hW_real : DifferentiableAt ℝ W z :=
    (Complex.ofRealCLM.differentiableAt.comp z (hu_diff z)).add
      ((Complex.ofRealCLM.differentiableAt.comp z (hv_diff z)).mul_const Complex.I)
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hW_real, ?_⟩
  have hfderiv_W : fderiv ℝ W z =
      Complex.ofRealCLM.comp (fderiv ℝ u z) +
        (Complex.ofRealCLM.comp (fderiv ℝ (harmonicConjugate u) z)).smulRight Complex.I := by
    have h1 : HasFDerivAt (fun w : ℂ ↦ (u w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hu_diff z).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ ↦ (harmonicConjugate u w : ℂ) * Complex.I)
        ((Complex.ofRealCLM.comp (fderiv ℝ (harmonicConjugate u) z)).smulRight Complex.I) z :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (hv_diff z).hasFDerivAt).smul_const Complex.I
    exact (h1.add h2).fderiv
  rw [hfderiv_W]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, fderiv_harmonicConjugate_one hu z,
    fderiv_harmonicConjugate_I hu z, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Existence of a global holomorphic function `W : ℂ → ℂ` with `(W z).re = u z` for any
globally harmonic function `u : ℂ → ℝ` (`InnerProductSpace.HarmonicOnNhd u Set.univ`). -/
theorem exists_differentiable_re_eq_of_harmonicOnNhd_univ {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u univ) :
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧ ∀ z : ℂ, (W z).re = u z := by
  refine ⟨fun z ↦ (u z : ℂ) + (harmonicConjugate u z : ℂ) * Complex.I,
    differentiable_harmonicCompletion_of_harmonicOnNhd_univ hu, fun z ↦ ?_⟩
  simp

/-- Complex derivative of an entire function `W : ℂ → ℂ` in terms of the real partial
derivatives of its real part `u z = (W z).re`:
`deriv W z = ∂_x u z - i ∂_y u z`. -/
theorem deriv_eq_of_differentiable_re_eq {u : ℂ → ℝ} {W : ℂ → ℂ}
    (hW : Differentiable ℂ W) (hre : ∀ z : ℂ, (W z).re = u z) (z : ℂ) :
    deriv W z = (fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ) := by
  have hWr : DifferentiableAt ℝ W z := (hW z).restrictScalars ℝ
  have hcr : fderiv ℝ W z Complex.I = Complex.I * fderiv ℝ W z 1 := by
    simpa [smul_eq_mul] using (differentiableAt_complex_iff_differentiableAt_real.mp (hW z)).2
  have hd_eq : fderiv ℝ W z 1 = deriv W z := by
    have hd : HasFDerivAt W
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv W z)).restrictScalars ℝ) z := by
      simpa using (hW z).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [hd.fderiv]
    simp
  have hu_eq : u = Complex.reCLM ∘ W := funext fun w ↦ (hre w).symm
  have hfu : fderiv ℝ u z = Complex.reCLM.comp (fderiv ℝ W z) := by
    rw [hu_eq, fderiv_comp z Complex.reCLM.differentiableAt hWr, Complex.reCLM.fderiv]
  have hfu1 : fderiv ℝ u z 1 = (deriv W z).re := by
    rw [hfu]
    simp [hd_eq]
  have hfuI : fderiv ℝ u z Complex.I = -(deriv W z).im := by
    rw [hfu]
    simp [hcr, hd_eq]
  rw [hfu1, hfuI]
  apply Complex.ext <;> simp

/-- Squared modulus of the complex derivative of an entire function `W : ℂ → ℂ` equals the
squared Euclidean gradient norm `(∂_x u z)² + (∂_y u z)²` of its real part `u z = (W z).re`. -/
theorem norm_deriv_sq_eq_grad_sq_of_re_eq {u : ℂ → ℝ} {W : ℂ → ℂ}
    (hW : Differentiable ℂ W) (hre : ∀ z : ℂ, (W z).re = u z) (z : ℂ) :
    ‖deriv W z‖ ^ 2 = (fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z Complex.I) ^ 2 := by
  rw [deriv_eq_of_differentiable_re_eq hW hre z, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    sub_zero, sub_im, mul_im, one_mul, zero_add]
  ring

end Papers.arxiv_2505_03430
