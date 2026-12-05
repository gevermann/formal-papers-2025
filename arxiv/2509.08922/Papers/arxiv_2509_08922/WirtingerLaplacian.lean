module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nikitin, "On planar harmonic functions
   with identical Jacobians", arXiv:2509.08922, https://arxiv.org/abs/2509.08922. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08922.Defs
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Wirtinger Derivatives, the Laplacian, and the Auxiliary Functions $R$ and $Q$

This module develops the Wirtinger calculus identities underlying Theorem A and Section 2 of
Ivan Nikitin, *On planar harmonic functions with identical Jacobians* (`arXiv:2509.08922`,
`Nikitin.tex`), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2509_08922.wirtingerMixedDeriv_eq_quarter_laplacian`:
  $u_{z\bar z} = \frac{1}{4}\Delta u$ for $C^2$ real-valued functions on $\mathbb{C}$.
* `Papers.arxiv_2509_08922.harmonicAt_iff_wirtingerMixedDeriv_eq_zero` and
  `Papers.arxiv_2509_08922.harmonicOnNhd_iff_wirtingerMixedDeriv_eq_zero`:
  characterization of harmonicity by vanishing of $u_{z\bar z}$.
* `Papers.arxiv_2509_08922.negLogDerivZZBar_one_sub_norm_sq` and
  `Papers.arxiv_2509_08922.negLogDerivZZBar_complexJacobian`:
  equation (1) of `Nikitin.tex`, $(-\ln J)_{z\bar z} = |\omega'|^2 / (1 - |\omega|^2)^2$.
* `Papers.arxiv_2509_08922.harmonicOnNhd_log_complexJacobian_iff_const_dilatation`:
  $\ln J$ is harmonic on $\mathbb{D}$ if and only if the dilatation $\omega$ is constant.
* `Papers.arxiv_2509_08922.harmonicOnNhd_auxHarmonicR_of_complexJacobian`:
  harmonicity of $R = \ln(J^2 (-\ln J)_{z\bar z})$ away from critical points of $\omega$.
* `Papers.arxiv_2509_08922.auxSchwarzianQ_eq_two_mul_schwarzian`:
  $Q = 2 S_\omega$ wherever $\omega'(z) \ne 0$.
-/

public section

namespace Papers.arxiv_2509_08922

open Complex InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Private Wirtinger calculus helpers -/

private lemma planarWirtingerDeriv_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) :
    planarWirtingerDeriv f z = (2 : ℂ)⁻¹ * (L 1 - I * L I) := by
  rw [planarWirtingerDeriv_eq_fderiv, hf.fderiv]

private lemma planarWirtingerDerivBar_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) :
    planarWirtingerDerivBar f z = (2 : ℂ)⁻¹ * (L 1 + I * L I) := by
  rw [planarWirtingerDerivBar_eq_fderiv, hf.fderiv]

private lemma planarWirtingerDeriv_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDeriv f₁ z - planarWirtingerDeriv f₂ z := by
  have hsub : HasFDerivAt (fun w ↦ f₁ w - f₂ w) (fderiv ℝ f₁ z - fderiv ℝ f₂ z) z :=
    h₁.hasFDerivAt.sub h₂.hasFDerivAt
  rw [planarWirtingerDeriv_of_hasFDerivAt hsub,
    planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma planarWirtingerDerivBar_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDerivBar (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDerivBar f₁ z - planarWirtingerDerivBar f₂ z := by
  have hsub : HasFDerivAt (fun w ↦ f₁ w - f₂ w) (fderiv ℝ f₁ z - fderiv ℝ f₂ z) z :=
    h₁.hasFDerivAt.sub h₂.hasFDerivAt
  rw [planarWirtingerDerivBar_of_hasFDerivAt hsub,
    planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma planarWirtingerDeriv_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w * f₂ w) z =
      f₁ z * planarWirtingerDeriv f₂ z + planarWirtingerDeriv f₁ z * f₂ z := by
  have hmul : HasFDerivAt (fun w ↦ f₁ w * f₂ w)
      (f₁ z • fderiv ℝ f₂ z + f₂ z • fderiv ℝ f₁ z) z :=
    h₁.hasFDerivAt.mul h₂.hasFDerivAt
  rw [planarWirtingerDeriv_of_hasFDerivAt hmul, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDerivBar_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDerivBar (fun w ↦ f₁ w * f₂ w) z =
      f₁ z * planarWirtingerDerivBar f₂ z + planarWirtingerDerivBar f₁ z * f₂ z := by
  have hmul : HasFDerivAt (fun w ↦ f₁ w * f₂ w)
      (f₁ z • fderiv ℝ f₂ z + f₂ z • fderiv ℝ f₁ z) z :=
    h₁.hasFDerivAt.mul h₂.hasFDerivAt
  rw [planarWirtingerDerivBar_of_hasFDerivAt hmul, planarWirtingerDerivBar_eq_fderiv,
    planarWirtingerDerivBar_eq_fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDeriv_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_mul (differentiableAt_const c) hf, planarWirtingerDeriv_const,
    zero_mul, add_zero]

private lemma differentiableAt_real_inv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z :=
  ((differentiableAt_inv (𝕜 := ℂ) hfz).restrictScalars ℝ).comp z hf

private lemma differentiableAt_real_div {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (h₂z : f₂ z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f₁ w / f₂ w) z := by
  simpa only [div_eq_mul_inv] using h₁.fun_mul (differentiableAt_real_inv h₂ h₂z)

private lemma planarWirtingerDeriv_inv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z = -planarWirtingerDeriv f z / (f z) ^ 2 := by
  have hcomp : planarWirtingerDeriv (Inv.inv ∘ f) z =
      deriv (Inv.inv : ℂ → ℂ) (f z) * planarWirtingerDeriv f z :=
    planarWirtingerDeriv_comp_of_differentiableAt_left (differentiableAt_inv hfz) hf
  change planarWirtingerDeriv (Inv.inv ∘ f) z = _
  rw [hcomp, (hasDerivAt_inv hfz).deriv]
  ring

private lemma planarWirtingerDerivBar_inv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    planarWirtingerDerivBar (fun w ↦ (f w)⁻¹) z = -planarWirtingerDerivBar f z / (f z) ^ 2 := by
  have hcomp : planarWirtingerDerivBar (Inv.inv ∘ f) z =
      deriv (Inv.inv : ℂ → ℂ) (f z) * planarWirtingerDerivBar f z :=
    planarWirtingerDerivBar_comp_of_differentiableAt_left (differentiableAt_inv hfz) hf
  change planarWirtingerDerivBar (Inv.inv ∘ f) z = _
  rw [hcomp, (hasDerivAt_inv hfz).deriv]
  ring

private lemma planarWirtingerDeriv_div {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (h₂z : f₂ z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ f₁ w / f₂ w) z =
      (planarWirtingerDeriv f₁ z * f₂ z - f₁ z * planarWirtingerDeriv f₂ z) / (f₂ z) ^ 2 := by
  have hinv := differentiableAt_real_inv h₂ h₂z
  simp_rw [div_eq_mul_inv]
  rw [planarWirtingerDeriv_mul h₁ hinv, planarWirtingerDeriv_inv h₂ h₂z]
  field_simp [h₂z]
  ring

private lemma planarWirtingerDerivBar_div {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (h₂z : f₂ z ≠ 0) :
    planarWirtingerDerivBar (fun w ↦ f₁ w / f₂ w) z =
      (planarWirtingerDerivBar f₁ z * f₂ z - f₁ z * planarWirtingerDerivBar f₂ z) / (f₂ z) ^ 2 := by
  have hinv := differentiableAt_real_inv h₂ h₂z
  simp_rw [div_eq_mul_inv]
  rw [planarWirtingerDerivBar_mul h₁ hinv, planarWirtingerDerivBar_inv h₂ h₂z]
  field_simp [h₂z]
  ring

private lemma differentiableAt_real_conj_comp {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun w ↦ conj (v w)) z :=
  Complex.conjCLE.differentiableAt.comp z hv

private lemma planarWirtingerDeriv_conj_of_differentiableAt {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℂ v z) :
    planarWirtingerDeriv (fun w ↦ conj (v w)) z = 0 := by
  have hconj : DifferentiableAt ℝ (conj : ℂ → ℂ) (v z) := Complex.conjCLE.differentiableAt
  change planarWirtingerDeriv ((conj : ℂ → ℂ) ∘ v) z = 0
  rw [planarWirtingerDeriv_comp hconj (hv.restrictScalars ℝ),
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
    planarWirtingerDerivBar_of_differentiableAt hv]
  simp

private lemma planarWirtingerDerivBar_conj_of_differentiableAt {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℂ v z) :
    planarWirtingerDerivBar (fun w ↦ conj (v w)) z = conj (deriv v z) := by
  have hconj : DifferentiableAt ℝ (conj : ℂ → ℂ) (v z) := Complex.conjCLE.differentiableAt
  change planarWirtingerDerivBar ((conj : ℂ → ℂ) ∘ v) z = conj (deriv v z)
  rw [planarWirtingerDerivBar_comp hconj (hv.restrictScalars ℝ),
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
    planarWirtingerDeriv_of_differentiableAt hv]
  simp

private lemma planarWirtingerDeriv_ofReal_comp {ψ : ℝ → ℝ} {g : ℂ → ℝ} {ψ' : ℝ} {z : ℂ}
    (hψ : HasDerivAt ψ ψ' (g z)) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ (ψ (g w) : ℂ)) z =
      (ψ' : ℂ) * planarWirtingerDeriv (fun w ↦ (g w : ℂ)) z := by
  have hcomp_real : HasFDerivAt (fun w ↦ ψ (g w)) (ψ' • fderiv ℝ g z) z :=
    hψ.comp_hasFDerivAt z hg.hasFDerivAt
  have h1 : HasFDerivAt (fun w ↦ (ψ (g w) : ℂ))
      (Complex.ofRealCLM.comp (ψ' • fderiv ℝ g z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hcomp_real
  have h2 : HasFDerivAt (fun w ↦ (g w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt
  rw [planarWirtingerDeriv_of_hasFDerivAt h1, planarWirtingerDeriv_of_hasFDerivAt h2]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  ring

private lemma ofReal_norm_sq_eq_mul_conj (w : ℂ) :
    ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma differentiableAt_real_norm_sq {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℂ v z) :
    DifferentiableAt ℝ (fun w ↦ ‖v w‖ ^ 2) z := by
  have hvr : DifferentiableAt ℝ v z := hv.restrictScalars ℝ
  have hre : DifferentiableAt ℝ (fun w ↦ (v w).re) z := Complex.reCLM.differentiableAt.comp z hvr
  have him : DifferentiableAt ℝ (fun w ↦ (v w).im) z := Complex.imCLM.differentiableAt.comp z hvr
  have heq : (fun w ↦ ‖v w‖ ^ 2) = fun w ↦ (v w).re ^ 2 + (v w).im ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  exact (hre.pow 2).add (him.pow 2)

private lemma contDiffAt_real_norm_sq {v : ℂ → ℂ} {z : ℂ}
    (hv : AnalyticAt ℂ v z) :
    ContDiffAt ℝ 2 (fun w ↦ ‖v w‖ ^ 2) z := by
  have hvr : ContDiffAt ℝ 2 v z := (hv.contDiffAt.restrict_scalars ℝ).of_le le_top
  have hre : ContDiffAt ℝ 2 (fun w ↦ (v w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z hvr
  have him : ContDiffAt ℝ 2 (fun w ↦ (v w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z hvr
  have heq : (fun w ↦ ‖v w‖ ^ 2) = fun w ↦ (v w).re ^ 2 + (v w).im ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  exact (hre.pow 2).add (him.pow 2)

private lemma planarWirtingerDeriv_ofReal_norm_sq {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℂ v z) :
    planarWirtingerDeriv (fun w ↦ ((‖v w‖ ^ 2 : ℝ) : ℂ)) z = deriv v z * conj (v z) := by
  simp_rw [ofReal_norm_sq_eq_mul_conj]
  have hvr : DifferentiableAt ℝ v z := hv.restrictScalars ℝ
  rw [planarWirtingerDeriv_mul hvr (differentiableAt_real_conj_comp hvr),
    planarWirtingerDeriv_of_differentiableAt hv,
    planarWirtingerDeriv_conj_of_differentiableAt hv]
  ring

private lemma eventuallyEq_wirtingerMixedDeriv {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (h : u₁ =ᶠ[𝓝 z] u₂) :
    wirtingerMixedDeriv u₁ z = wirtingerMixedDeriv u₂ z := by
  have h1 : (fun w ↦ (u₁ w : ℂ)) =ᶠ[𝓝 z] (fun w ↦ (u₂ w : ℂ)) :=
    h.mono fun w hw ↦ congrArg ((↑) : ℝ → ℂ) hw
  have h2 : planarWirtingerDeriv (fun w ↦ (u₁ w : ℂ)) =ᶠ[𝓝 z]
      planarWirtingerDeriv (fun w ↦ (u₂ w : ℂ)) := by
    filter_upwards [h1.eventuallyEq_nhds] with w hw
    exact hw.planarWirtingerDeriv
  rw [wirtingerMixedDeriv_apply, wirtingerMixedDeriv_apply]
  exact h2.planarWirtingerDerivBar

private lemma planarWirtingerDeriv_log_norm_sq {h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hhz : h z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ (Real.log (‖h w‖ ^ 2) : ℂ)) z = logDeriv h z := by
  have hpos : ‖h z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hhz)
  have hstep := planarWirtingerDeriv_ofReal_comp (Real.hasDerivAt_log hpos)
    (differentiableAt_real_norm_sq hh)
  rw [hstep, planarWirtingerDeriv_ofReal_norm_sq hh, logDeriv_apply,
    Complex.ofReal_inv, ofReal_norm_sq_eq_mul_conj]
  have hconj : conj (h z) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hhz
  field_simp [hhz, hconj]

/-! ### Mixed Wirtinger derivative and the Laplacian -/

/-- For a $C^2$ real-valued function $u : \mathbb{C} \to \mathbb{R}$, the mixed Wirtinger
derivative satisfies $u_{z\bar z} = \frac{1}{4}\Delta u$. -/
theorem wirtingerMixedDeriv_eq_quarter_laplacian {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    wirtingerMixedDeriv u z = (((4 : ℝ)⁻¹ * Laplacian.laplacian u z : ℝ) : ℂ) := by
  have hdiff_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact hw.differentiableAt (by simp)
  have hpw_ev : planarWirtingerDeriv (fun w ↦ (u w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ u w 1 : ℂ) - I * (fderiv ℝ u w I : ℂ)) := by
    filter_upwards [hdiff_ev] with w hw
    have hf : HasFDerivAt (fun ζ ↦ (u ζ : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u w)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w hw.hasFDerivAt
    rw [planarWirtingerDeriv_of_hasFDerivAt hf]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdir : ∀ a : ℂ, HasFDerivAt (fun w ↦ (fderiv ℝ u w a : ℂ))
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ a)).comp
        (fderiv ℝ (fderiv ℝ u) z)) z := by
    intro a
    exact (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ a)).hasFDerivAt.comp z
      hfd_diff.hasFDerivAt
  have h1 := hdir 1
  have hI := hdir I
  have hI_mul : HasFDerivAt (fun w ↦ I * (fderiv ℝ u w I : ℂ))
      (I • ((Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ I)).comp
        (fderiv ℝ (fderiv ℝ u) z)) + (fderiv ℝ u z I : ℂ) • (0 : ℂ →L[ℝ] ℂ)) z :=
    (hasFDerivAt_const I z).mul hI
  have hsub := h1.sub hI_mul
  have htot : HasFDerivAt
      (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ u w 1 : ℂ) - I * (fderiv ℝ u w I : ℂ)))
      ((2 : ℂ)⁻¹ • _ + (((fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ)) • (0 : ℂ →L[ℝ] ℂ))) z :=
    (hasFDerivAt_const (2 : ℂ)⁻¹ z).mul hsub
  rw [wirtingerMixedDeriv_apply, hpw_ev.planarWirtingerDerivBar,
    planarWirtingerDerivBar_of_hasFDerivAt htot]
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, zero_apply, mul_zero, add_zero]
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
    (hu.isSymmSndFDerivAt (by simp)).eq 1 I
  rw [hsymm]
  have hlap : Laplacian.laplacian u z =
      fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I := by
    have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane u) z
    simpa [iteratedFDeriv_two_apply] using h
  rw [hlap]
  push_cast
  have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
  linear_combination
    -(4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z I I : ℂ) * hI2

/-- A $C^2$ real-valued function on $\mathbb{C}$ is harmonic at `z` if and only if its mixed
Wirtinger derivative vanishes in a neighborhood of `z`. -/
theorem harmonicAt_iff_wirtingerMixedDeriv_eq_zero {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    InnerProductSpace.HarmonicAt u z ↔ wirtingerMixedDeriv u =ᶠ[𝓝 z] 0 := by
  have hev : ∀ᶠ w in 𝓝 z,
      wirtingerMixedDeriv u w = (((4 : ℝ)⁻¹ * Laplacian.laplacian u w : ℝ) : ℂ) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact wirtingerMixedDeriv_eq_quarter_laplacian hw
  constructor
  · intro h
    filter_upwards [hev, h.2] with w hw hlap
    have hlap' : Laplacian.laplacian u w = 0 := hlap
    change wirtingerMixedDeriv u w = 0
    rw [hw, hlap']
    simp
  · intro h
    refine ⟨hu, ?_⟩
    filter_upwards [hev, h] with w hw hzero
    have hzero' : wirtingerMixedDeriv u w = 0 := hzero
    rw [hw] at hzero'
    have hreal : (4 : ℝ)⁻¹ * Laplacian.laplacian u w = 0 :=
      Complex.ofReal_eq_zero.mp hzero'
    exact (mul_eq_zero.mp hreal).resolve_left (by norm_num)

/-- A $C^2$ real-valued function on an open set `U ⊆ ℂ` is harmonic on `U` if and only if its
mixed Wirtinger derivative vanishes everywhere on `U`. -/
theorem harmonicOnNhd_iff_wirtingerMixedDeriv_eq_zero {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    InnerProductSpace.HarmonicOnNhd u U ↔ ∀ z ∈ U, wirtingerMixedDeriv u z = 0 := by
  constructor
  · intro h z hz
    have hcd : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
    exact ((harmonicAt_iff_wirtingerMixedDeriv_eq_zero hcd).mp (h z hz)).self_of_nhds
  · intro h z hz
    have hcd : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
    rw [harmonicAt_iff_wirtingerMixedDeriv_eq_zero hcd]
    filter_upwards [hU.mem_nhds hz] with w hw
    exact h w hw

/-! ### Linearity and log-harmonicity -/

/-- Negation rule for `wirtingerMixedDeriv` on $C^2$ real-valued functions. -/
theorem wirtingerMixedDeriv_neg {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    wirtingerMixedDeriv (fun w ↦ -u w) z = -wirtingerMixedDeriv u z := by
  rw [wirtingerMixedDeriv_eq_quarter_laplacian hu.neg,
    wirtingerMixedDeriv_eq_quarter_laplacian hu]
  have hlap : Laplacian.laplacian (fun w ↦ -u w) z = -Laplacian.laplacian u z :=
    congrFun (InnerProductSpace.laplacian_neg (f := u)) z
  rw [hlap]
  push_cast
  ring

/-- Additivity of `wirtingerMixedDeriv` on $C^2$ real-valued functions. -/
theorem wirtingerMixedDeriv_add {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    wirtingerMixedDeriv (fun w ↦ u w + v w) z =
      wirtingerMixedDeriv u z + wirtingerMixedDeriv v z := by
  rw [wirtingerMixedDeriv_eq_quarter_laplacian (hu.add hv),
    wirtingerMixedDeriv_eq_quarter_laplacian hu,
    wirtingerMixedDeriv_eq_quarter_laplacian hv]
  have hlap : Laplacian.laplacian (fun w ↦ u w + v w) z =
      Laplacian.laplacian u z + Laplacian.laplacian v z :=
    hu.laplacian_add hv
  rw [hlap]
  push_cast
  ring

/-- For an analytic function `h` nonzero at `z`, $(\ln |h|^2)_{z\bar z}(z) = 0$. -/
theorem wirtingerMixedDeriv_log_norm_sq_eq_zero {h : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hhz : h z ≠ 0) :
    wirtingerMixedDeriv (fun w ↦ Real.log (‖h w‖ ^ 2)) z = 0 := by
  have heq : (fun w ↦ Real.log (‖h w‖ ^ 2)) = fun w ↦ (2 : ℝ) • Real.log ‖h w‖ := by
    ext w
    simp [Real.log_pow]
  have hharm : InnerProductSpace.HarmonicAt (fun w ↦ Real.log (‖h w‖ ^ 2)) z := by
    rw [heq]
    exact (hh.harmonicAt_log_norm hhz).const_smul
  exact ((harmonicAt_iff_wirtingerMixedDeriv_eq_zero hharm.1).mp hharm).self_of_nhds

/-! ### Wirtinger derivatives of $-\ln(1 - |v|^2)$ and equation (1) -/

/-- First Wirtinger derivative $\partial_z(-\ln(1 - |v|^2)) = v'\bar v / (1 - |v|^2)$ for an
analytic function $v$ with $|v(z)| < 1$. -/
theorem planarWirtingerDeriv_neg_log_one_sub_norm_sq {v : ℂ → ℂ} {z : ℂ}
    (hv : AnalyticAt ℂ v z) (hnorm : ‖v z‖ < 1) :
    Complex.planarWirtingerDeriv (fun w ↦ (-Real.log (1 - ‖v w‖ ^ 2) : ℂ)) z =
      deriv v z * conj (v z) / ((1 - ‖v z‖ ^ 2 : ℝ) : ℂ) := by
  have hpos : 0 < 1 - ‖v z‖ ^ 2 := by nlinarith [norm_nonneg (v z)]
  have hψ : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-(1 - ‖v z‖ ^ 2)⁻¹) (1 - ‖v z‖ ^ 2) :=
    (Real.hasDerivAt_log hpos.ne').neg
  have hg : DifferentiableAt ℝ (fun w ↦ 1 - ‖v w‖ ^ 2) z :=
    (differentiableAt_const (1 : ℝ)).sub (differentiableAt_real_norm_sq hv.differentiableAt)
  have hstep := planarWirtingerDeriv_ofReal_comp hψ hg
  have heq_neg : (fun w ↦ (-Real.log (1 - ‖v w‖ ^ 2) : ℂ)) =
      fun w ↦ ((-Real.log (1 - ‖v w‖ ^ 2) : ℝ) : ℂ) := by
    ext w; simp
  have hcast_eq : (fun w ↦ ((1 - ‖v w‖ ^ 2 : ℝ) : ℂ)) =
      fun w ↦ (1 : ℂ) - ((‖v w‖ ^ 2 : ℝ) : ℂ) := by
    ext w; push_cast; rfl
  have hns_diff : DifferentiableAt ℝ (fun w ↦ ((‖v w‖ ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_real_norm_sq hv.differentiableAt)
  rw [heq_neg, hstep, hcast_eq,
    planarWirtingerDeriv_sub (differentiableAt_const (1 : ℂ)) hns_diff,
    planarWirtingerDeriv_const, zero_sub,
    planarWirtingerDeriv_ofReal_norm_sq hv.differentiableAt]
  push_cast
  ring

/-- Mixed Wirtinger derivative $(-\ln(1 - |v|^2))_{z\bar z} = |v'|^2 / (1 - |v|^2)^2$ for an
analytic function $v$ with $|v(z)| < 1$. -/
theorem negLogDerivZZBar_one_sub_norm_sq {v : ℂ → ℂ} {z : ℂ}
    (hv : AnalyticAt ℂ v z) (hnorm : ‖v z‖ < 1) :
    negLogDerivZZBar (fun w ↦ 1 - ‖v w‖ ^ 2) z =
      ((‖deriv v z‖ ^ 2 / (1 - ‖v z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hcont : ContinuousAt (fun w ↦ ‖v w‖) z := hv.continuousAt.norm
  have hlt_ev : ∀ᶠ w in 𝓝 z, ‖v w‖ < 1 := hcont.eventually (Iio_mem_nhds hnorm)
  have hev : planarWirtingerDeriv (fun ζ ↦ ((-Real.log (1 - ‖v ζ‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ deriv v w * conj (v w) / (1 - v w * conj (v w)) := by
    filter_upwards [hv.eventually_analyticAt, hlt_ev] with w hvw hnw
    have hneg_eq : (fun ζ ↦ ((-Real.log (1 - ‖v ζ‖ ^ 2) : ℝ) : ℂ)) =
        fun ζ ↦ (-Real.log (1 - ‖v ζ‖ ^ 2) : ℂ) := by
      ext ζ; simp
    rw [hneg_eq, planarWirtingerDeriv_neg_log_one_sub_norm_sq hvw hnw]
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_one, ofReal_norm_sq_eq_mul_conj]
  rw [negLogDerivZZBar_apply, wirtingerMixedDeriv_apply, hev.planarWirtingerDerivBar]
  have hdv : DifferentiableAt ℂ (deriv v) z := hv.deriv.differentiableAt
  have hvr : DifferentiableAt ℝ v z := hv.differentiableAt.restrictScalars ℝ
  have hdvr : DifferentiableAt ℝ (deriv v) z := hdv.restrictScalars ℝ
  have hconj_v : DifferentiableAt ℝ (fun w ↦ conj (v w)) z := differentiableAt_real_conj_comp hvr
  have hnum : DifferentiableAt ℝ (fun w ↦ deriv v w * conj (v w)) z := hdvr.mul hconj_v
  have hden : DifferentiableAt ℝ (fun w ↦ 1 - v w * conj (v w)) z :=
    (differentiableAt_const (1 : ℂ)).sub (hvr.fun_mul hconj_v)
  have hpos : 0 < 1 - ‖v z‖ ^ 2 := by nlinarith [norm_nonneg (v z)]
  have hden_ne : (1 : ℂ) - v z * conj (v z) ≠ 0 := by
    rw [← ofReal_norm_sq_eq_mul_conj]
    have : ((1 - ‖v z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simpa using this
  rw [planarWirtingerDerivBar_div hnum hden hden_ne,
    planarWirtingerDerivBar_mul hdvr hconj_v,
    planarWirtingerDerivBar_of_differentiableAt hdv,
    planarWirtingerDerivBar_conj_of_differentiableAt hv.differentiableAt,
    planarWirtingerDerivBar_sub (differentiableAt_const (1 : ℂ)) (hvr.fun_mul hconj_v),
    planarWirtingerDerivBar_const,
    planarWirtingerDerivBar_mul hvr hconj_v,
    planarWirtingerDerivBar_of_differentiableAt hv.differentiableAt,
    planarWirtingerDerivBar_conj_of_differentiableAt hv.differentiableAt]
  have hcast : ((‖deriv v z‖ ^ 2 / (1 - ‖v z‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      deriv v z * conj (deriv v z) / (1 - v z * conj (v z)) ^ 2 := by
    rw [Complex.ofReal_div, ofReal_norm_sq_eq_mul_conj, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, ofReal_norm_sq_eq_mul_conj]
  rw [hcast]
  field_simp [hden_ne]
  ring

/-! ### Decomposition helper for sense-preserving harmonic mappings on the disk -/

private lemma exists_decomp_jacobian_factorization {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    (hsp : Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1)) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, deriv h w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        Complex.complexJacobian f w =
          ‖deriv h w‖ ^ 2 * (1 - ‖Complex.harmonicDilatation f w‖ ^ 2)) := by
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  refine ⟨h, hh, ?_, ?_⟩
  · intro w hw
    have hev : f =ᶠ[𝓝 w] fun ζ ↦ h ζ + conj (g ζ) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
      exact hfg ζ hζ
    have hJw : Complex.complexJacobian f w = ‖deriv h w‖ ^ 2 - ‖deriv g w‖ ^ 2 := by
      rw [Complex.complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
        ← Complex.complexJacobian_apply,
        Complex.complexJacobian_add_conj (hh w hw).differentiableAt (hg w hw).differentiableAt]
    have hpos : 0 < Complex.complexJacobian f w :=
      (Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hsp) w hw
    have hdh_pos : 0 < ‖deriv h w‖ ^ 2 := by nlinarith [sq_nonneg ‖deriv g w‖]
    intro h0
    rw [h0, norm_zero] at hdh_pos
    norm_num at hdh_pos
  · intro w hw
    have hev : f =ᶠ[𝓝 w] fun ζ ↦ h ζ + conj (g ζ) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
      exact hfg ζ hζ
    have hJw : Complex.complexJacobian f w = ‖deriv h w‖ ^ 2 - ‖deriv g w‖ ^ 2 := by
      rw [Complex.complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
        ← Complex.complexJacobian_apply,
        Complex.complexJacobian_add_conj (hh w hw).differentiableAt (hg w hw).differentiableAt]
    have hωw : Complex.harmonicDilatation f w = deriv g w / deriv h w :=
      Complex.harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hh hg hfg hw
    have hpos : 0 < Complex.complexJacobian f w :=
      (Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hsp) w hw
    have hdh_ne : ‖deriv h w‖ ≠ 0 := by
      intro h0
      rw [h0] at hJw
      nlinarith [sq_nonneg ‖deriv g w‖]
    rw [hJw, hωw, norm_div]
    field_simp [hdh_ne]

private lemma contDiffAt_log_one_sub_norm_sq {ω : ℂ → ℂ} {z : ℂ}
    (hω : AnalyticAt ℂ ω z) (hnorm : ‖ω z‖ < 1) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log (1 - ‖ω w‖ ^ 2)) z := by
  have hpos : 0 < 1 - ‖ω z‖ ^ 2 := by nlinarith [norm_nonneg (ω z)]
  exact ((contDiffAt_const (c := (1 : ℝ))).sub (contDiffAt_real_norm_sq hω)).log hpos.ne'

private lemma contDiffOn_log_complexJacobian {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    (hsp : Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1)) :
    ContDiffOn ℝ 2 (fun w ↦ Real.log (Complex.complexJacobian f w)) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨h, hh, hdh, hJ⟩ := exists_decomp_jacobian_factorization hf hsp
  have hω := Complex.analyticOnNhd_harmonicDilatation isOpen_ball hf hsp
  intro z hz
  have hev : (fun w ↦ Real.log (Complex.complexJacobian f w)) =ᶠ[𝓝 z]
      fun w ↦ Real.log (‖deriv h w‖ ^ 2) + Real.log (1 - ‖Complex.harmonicDilatation f w‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hdh_pos : 0 < ‖deriv h w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hdh w hw))
    have h1_pos : 0 < 1 - ‖Complex.harmonicDilatation f w‖ ^ 2 := by
      have := hsp.norm_harmonicDilatation_lt_one hw
      nlinarith [norm_nonneg (Complex.harmonicDilatation f w)]
    rw [hJ w hw, Real.log_mul hdh_pos.ne' h1_pos.ne']
  have hcd1 : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖deriv h w‖ ^ 2)) z := by
    have hpos : ‖deriv h z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdh z hz))
    exact (contDiffAt_real_norm_sq (hh z hz).deriv).log hpos
  have hcd2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (1 - ‖Complex.harmonicDilatation f w‖ ^ 2)) z :=
    contDiffAt_log_one_sub_norm_sq (hω z hz) (hsp.norm_harmonicDilatation_lt_one hz)
  exact ((hcd1.add hcd2).congr_of_eventuallyEq hev).contDiffWithinAt

/-! ### Equation (1), first-type criterion, and harmonicity of $R$ -/

/-- Equation (1) of `Nikitin.tex`: for a sense-preserving harmonic mapping `f` on the unit disk,
$(-\ln J_f)_{z\bar z} = |\omega'|^2 / (1 - |\omega|^2)^2$, where $\omega$ is the dilatation. -/
theorem negLogDerivZZBar_complexJacobian {f : ℂ → ℂ} {z : ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    (hsp : Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    negLogDerivZZBar (Complex.complexJacobian f) z =
      ((‖deriv (Complex.harmonicDilatation f) z‖ ^ 2 /
        (1 - ‖Complex.harmonicDilatation f z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h, hh, hdh, hJ⟩ := exists_decomp_jacobian_factorization hf hsp
  have hω := Complex.analyticOnNhd_harmonicDilatation isOpen_ball hf hsp
  have hev : (fun w ↦ -Real.log (Complex.complexJacobian f w)) =ᶠ[𝓝 z]
      fun w ↦ (-Real.log (‖deriv h w‖ ^ 2)) +
        (-Real.log (1 - ‖Complex.harmonicDilatation f w‖ ^ 2)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hdh_pos : 0 < ‖deriv h w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hdh w hw))
    have h1_pos : 0 < 1 - ‖Complex.harmonicDilatation f w‖ ^ 2 := by
      have := hsp.norm_harmonicDilatation_lt_one hw
      nlinarith [norm_nonneg (Complex.harmonicDilatation f w)]
    rw [hJ w hw, Real.log_mul hdh_pos.ne' h1_pos.ne']
    ring
  have hcd1 : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖deriv h w‖ ^ 2)) z := by
    have hpos : ‖deriv h z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdh z hz))
    exact (contDiffAt_real_norm_sq (hh z hz).deriv).log hpos
  have hcd2 : ContDiffAt ℝ 2 (fun w ↦ -Real.log (1 - ‖Complex.harmonicDilatation f w‖ ^ 2)) z :=
    (contDiffAt_log_one_sub_norm_sq (hω z hz) (hsp.norm_harmonicDilatation_lt_one hz)).neg
  rw [negLogDerivZZBar_apply, eventuallyEq_wirtingerMixedDeriv hev,
    wirtingerMixedDeriv_add hcd1.neg hcd2, wirtingerMixedDeriv_neg hcd1,
    wirtingerMixedDeriv_log_norm_sq_eq_zero (hh z hz).deriv (hdh z hz), neg_zero, zero_add,
    ← negLogDerivZZBar_apply]
  exact negLogDerivZZBar_one_sub_norm_sq (hω z hz) (hsp.norm_harmonicDilatation_lt_one hz)

/-- The log-Jacobian $\ln J_f$ of a sense-preserving harmonic mapping on the unit disk is harmonic
if and only if its harmonic dilatation is constant on the unit disk. -/
theorem harmonicOnNhd_log_complexJacobian_iff_const_dilatation {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    (hsp : Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log (Complex.complexJacobian f z))
      (Metric.ball (0 : ℂ) 1) ↔
    ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.harmonicDilatation f z = c := by
  have hC2 := contDiffOn_log_complexJacobian hf hsp
  rw [harmonicOnNhd_iff_wirtingerMixedDeriv_eq_zero isOpen_ball hC2]
  have hderiv_iff :
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        wirtingerMixedDeriv (fun w ↦ Real.log (Complex.complexJacobian f w)) z = 0) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (Complex.harmonicDilatation f) z = 0) := by
    refine forall₂_congr fun z hz ↦ ?_
    have hcd : ContDiffAt ℝ 2 (fun w ↦ Real.log (Complex.complexJacobian f w)) z :=
      hC2.contDiffAt (isOpen_ball.mem_nhds hz)
    have hneg : negLogDerivZZBar (Complex.complexJacobian f) z =
        -wirtingerMixedDeriv (fun w ↦ Real.log (Complex.complexJacobian f w)) z := by
      rw [negLogDerivZZBar_apply, wirtingerMixedDeriv_neg hcd]
    have h1_pos : 0 < 1 - ‖Complex.harmonicDilatation f z‖ ^ 2 := by
      have := hsp.norm_harmonicDilatation_lt_one hz
      nlinarith [norm_nonneg (Complex.harmonicDilatation f z)]
    rw [← neg_eq_zero, ← hneg, negLogDerivZZBar_complexJacobian hf hsp hz,
      Complex.ofReal_eq_zero, div_eq_zero_iff]
    constructor
    · intro h
      have hsq : ‖deriv (Complex.harmonicDilatation f) z‖ ^ 2 = 0 :=
        h.resolve_right (pow_ne_zero 2 h1_pos.ne')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h
      left
      simp [h]
  rw [hderiv_iff]
  constructor
  · intro hd
    have hdiff := Complex.differentiableOn_harmonicDilatation isOpen_ball hf hsp
    exact isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hdiff fun z hz ↦ hd z hz
  · rintro ⟨c, hc⟩ z hz
    have hev : Complex.harmonicDilatation f =ᶠ[𝓝 z] fun _ ↦ c := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hc w hw
    rw [hev.deriv_eq, deriv_const]

/-- The auxiliary function $R = \ln(J_f^2 (-\ln J_f)_{z\bar z})$ is harmonic on the unit disk
away from critical points of the harmonic dilatation $\omega$. -/
theorem harmonicOnNhd_auxHarmonicR_of_complexJacobian {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    (hsp : Complex.IsSensePreservingOn f (Metric.ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (auxHarmonicR (Complex.complexJacobian f))
      {z ∈ Metric.ball (0 : ℂ) 1 | deriv (Complex.harmonicDilatation f) z ≠ 0} := by
  obtain ⟨h, hh, hdh, hJ⟩ := exists_decomp_jacobian_factorization hf hsp
  have hω := Complex.analyticOnNhd_harmonicDilatation isOpen_ball hf hsp
  intro z ⟨hz, hdω⟩
  have hev : auxHarmonicR (Complex.complexJacobian f) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℝ) • Real.log ‖(deriv h w) ^ 2 * deriv (Complex.harmonicDilatation f) w‖ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h1_pos : 0 < 1 - ‖Complex.harmonicDilatation f w‖ ^ 2 := by
      have := hsp.norm_harmonicDilatation_lt_one hw
      nlinarith [norm_nonneg (Complex.harmonicDilatation f w)]
    have hmix : negLogMixedReal (Complex.complexJacobian f) w =
        ‖deriv (Complex.harmonicDilatation f) w‖ ^ 2 /
          (1 - ‖Complex.harmonicDilatation f w‖ ^ 2) ^ 2 := by
      rw [negLogMixedReal_apply, negLogDerivZZBar_complexJacobian hf hsp hw, Complex.ofReal_re]
    rw [auxHarmonicR_apply, hJ w hw, hmix]
    have hprod :
        (‖deriv h w‖ ^ 2 * (1 - ‖Complex.harmonicDilatation f w‖ ^ 2)) ^ 2 *
          (‖deriv (Complex.harmonicDilatation f) w‖ ^ 2 /
            (1 - ‖Complex.harmonicDilatation f w‖ ^ 2) ^ 2) =
        ‖(deriv h w) ^ 2 * deriv (Complex.harmonicDilatation f) w‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      field_simp [h1_pos.ne']
    rw [hprod, Real.log_pow]
    simp [smul_eq_mul]
  have hF : AnalyticAt ℂ
      (fun w ↦ (deriv h w) ^ 2 * deriv (Complex.harmonicDilatation f) w) z :=
    ((hh z hz).deriv.pow 2).mul (hω z hz).deriv
  have hFz : (deriv h z) ^ 2 * deriv (Complex.harmonicDilatation f) z ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (hdh z hz)) hdω
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr
    ((hF.harmonicAt_log_norm hFz).const_smul)

/-! ### Auxiliary Schwarzian identity $Q = 2 S_\omega$ -/

/-- Whenever $(-\ln J)_{z\bar z} = |\omega'|^2 / (1 - |\omega|^2)^2$ on an open set `U` for an
analytic map `ω` with `‖ω‖ < 1`, the auxiliary operator `auxSchwarzianQ J` equals twice the
Schwarzian derivative `TauCeti.schwarzian ω` at every point `z ∈ U` with `deriv ω z ≠ 0`. -/
theorem auxSchwarzianQ_eq_two_mul_schwarzian {J : ℂ → ℝ} {ω : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hω : AnalyticOnNhd ℂ ω U)
    (hnorm : ∀ z ∈ U, ‖ω z‖ < 1)
    (heq : ∀ z ∈ U, negLogDerivZZBar J z =
      ((‖deriv ω z‖ ^ 2 / (1 - ‖ω z‖ ^ 2) ^ 2 : ℝ) : ℂ))
    {z : ℂ} (hz : z ∈ U) (hdω : deriv ω z ≠ 0) :
    auxSchwarzianQ J z = 2 * TauCeti.schwarzian ω z := by
  have hdω_ev : ∀ᶠ w in 𝓝 z, deriv ω w ≠ 0 :=
    (hω z hz).deriv.continuousAt.eventually_ne hdω
  have hlog_ev : (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (‖deriv ω w‖ ^ 2) : ℂ) +
        (2 : ℂ) * (-Real.log (1 - ‖ω w‖ ^ 2) : ℂ) := by
    filter_upwards [hU.mem_nhds hz, hdω_ev] with w hw hdw
    have hnum_pos : 0 < ‖deriv ω w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdw)
    have h1_pos : 0 < 1 - ‖ω w‖ ^ 2 := by
      have := hnorm w hw
      nlinarith [norm_nonneg (ω w)]
    have hden_pos : 0 < (1 - ‖ω w‖ ^ 2) ^ 2 := sq_pos_of_pos h1_pos
    have hmix : negLogMixedReal J w = ‖deriv ω w‖ ^ 2 / (1 - ‖ω w‖ ^ 2) ^ 2 := by
      rw [negLogMixedReal_apply, heq w hw, Complex.ofReal_re]
    rw [hmix, Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_pow (1 - ‖ω w‖ ^ 2) 2]
    push_cast
    ring
  have hfirst_ev : planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ logDeriv (deriv ω) w +
        2 * (deriv ω w * conj (ω w) / (1 - ω w * conj (ω w))) := by
    filter_upwards [hlog_ev.eventuallyEq_nhds, hU.mem_nhds hz, hdω_ev] with w hlw hw hdw
    rw [hlw.planarWirtingerDeriv]
    have hcd1 : DifferentiableAt ℝ (fun ζ ↦ (Real.log (‖deriv ω ζ‖ ^ 2) : ℂ)) w := by
      have hpos : ‖deriv ω w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdw)
      exact Complex.ofRealCLM.differentiableAt.comp w
        ((differentiableAt_real_norm_sq (hω w hw).deriv.differentiableAt).log hpos)
    have hcd2 : DifferentiableAt ℝ (fun ζ ↦ (-Real.log (1 - ‖ω ζ‖ ^ 2) : ℂ)) w := by
      have hpos : 0 < 1 - ‖ω w‖ ^ 2 := by
        have := hnorm w hw
        nlinarith [norm_nonneg (ω w)]
      have hsub : DifferentiableAt ℝ (fun ζ ↦ 1 - ‖ω ζ‖ ^ 2) w :=
        (differentiableAt_const (1 : ℝ)).sub
          (differentiableAt_real_norm_sq (hω w hw).differentiableAt)
      exact (Complex.ofRealCLM.differentiableAt.comp w (hsub.log hpos.ne')).neg
    rw [planarWirtingerDeriv_add hcd1 (hcd2.const_mul (2 : ℂ)),
      planarWirtingerDeriv_log_norm_sq (hω w hw).deriv.differentiableAt hdw,
      planarWirtingerDeriv_const_mul 2 hcd2,
      planarWirtingerDeriv_neg_log_one_sub_norm_sq (hω w hw) (hnorm w hw)]
    congr 2
    rw [Complex.ofReal_sub, Complex.ofReal_one, ofReal_norm_sq_eq_mul_conj]
  have hA_diff : DifferentiableAt ℂ (logDeriv (deriv ω)) z := by
    have h1 : AnalyticAt ℂ (deriv (deriv ω)) z := (hω z hz).deriv.deriv
    have h2 : AnalyticAt ℂ (deriv ω) z := (hω z hz).deriv
    have heqA : logDeriv (deriv ω) = fun w ↦ deriv (deriv ω) w / deriv ω w := by
      ext w; exact logDeriv_apply (deriv ω) w
    rw [heqA]
    exact h1.differentiableAt.div h2.differentiableAt hdω
  have hωr : DifferentiableAt ℝ ω z := (hω z hz).differentiableAt.restrictScalars ℝ
  have hdωr : DifferentiableAt ℝ (deriv ω) z := (hω z hz).deriv.differentiableAt.restrictScalars ℝ
  have hconj_ω : DifferentiableAt ℝ (fun w ↦ conj (ω w)) z := differentiableAt_real_conj_comp hωr
  have hnum_diff : DifferentiableAt ℝ (fun w ↦ deriv ω w * conj (ω w)) z := hdωr.mul hconj_ω
  have hden_diff : DifferentiableAt ℝ (fun w ↦ 1 - ω w * conj (ω w)) z :=
    (differentiableAt_const (1 : ℂ)).sub (hωr.fun_mul hconj_ω)
  have h1_pos : 0 < 1 - ‖ω z‖ ^ 2 := by
    have := hnorm z hz
    nlinarith [norm_nonneg (ω z)]
  have hden_ne : (1 : ℂ) - ω z * conj (ω z) ≠ 0 := by
    rw [← ofReal_norm_sq_eq_mul_conj]
    have : ((1 - ‖ω z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1_pos.ne'
    simpa using this
  have hB_diff : DifferentiableAt ℝ
      (fun w ↦ deriv ω w * conj (ω w) / (1 - ω w * conj (ω w))) z :=
    differentiableAt_real_div hnum_diff hden_diff hden_ne
  have hB_pw : planarWirtingerDeriv
      (fun w ↦ deriv ω w * conj (ω w) / (1 - ω w * conj (ω w))) z =
      logDeriv (deriv ω) z * (deriv ω z * conj (ω z) / (1 - ω z * conj (ω z))) +
        (deriv ω z * conj (ω z) / (1 - ω z * conj (ω z))) ^ 2 := by
    rw [planarWirtingerDeriv_div hnum_diff hden_diff hden_ne,
      planarWirtingerDeriv_mul hdωr hconj_ω,
      planarWirtingerDeriv_of_differentiableAt (hω z hz).deriv.differentiableAt,
      planarWirtingerDeriv_conj_of_differentiableAt (hω z hz).differentiableAt,
      planarWirtingerDeriv_sub (differentiableAt_const (1 : ℂ)) (hωr.fun_mul hconj_ω),
      planarWirtingerDeriv_const,
      planarWirtingerDeriv_mul hωr hconj_ω,
      planarWirtingerDeriv_of_differentiableAt (hω z hz).differentiableAt,
      planarWirtingerDeriv_conj_of_differentiableAt (hω z hz).differentiableAt,
      logDeriv_apply]
    field_simp [hden_ne, hdω]
    ring
  rw [auxSchwarzianQ_apply, hfirst_ev.planarWirtingerDeriv, hfirst_ev.self_of_nhds,
    planarWirtingerDeriv_add (hA_diff.restrictScalars ℝ) (hB_diff.const_mul (2 : ℂ)),
    planarWirtingerDeriv_of_differentiableAt hA_diff,
    planarWirtingerDeriv_const_mul 2 hB_diff, hB_pw,
    TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hω z hz) hdω]
  ring

end Papers.arxiv_2509_08922
