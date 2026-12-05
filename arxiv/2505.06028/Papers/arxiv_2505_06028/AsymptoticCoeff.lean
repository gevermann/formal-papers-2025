module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import Papers.arxiv_2505_06028.AsymptoticTaylor
public import Papers.arxiv_2505_06028.SingularityContour

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Asymptotic Expansion Coefficients and Bounds (`arXiv:2505.06028`, Appendix A.4)

Defines the real order-$k$ asymptotic expansion coefficients `asymptCoeff` and cubic Wick
replacement `cubicWickTransform`, and proves their integrability, reality, explicit leading term
`asymptCoeff_zero`, odd-order vanishing when $\mathcal{C} = \emptyset$, and uniform boundedness
on bounded deviation balls (`arxiv.tex`, Appendix A.4, lines 3126–3486).

## Main declarations

- `asymptCoeff`, `cubicWickTransform`: order-$k$ expansion coefficients and cubic Wick transform.
- `asymptCoeff_zero`: explicit leading coefficient $a_0$.
- `asymptCoeff_odd_eq_zero_of_criticalSet_empty`: odd-$k$ vanishing when $\mathcal{C} = \emptyset$.
- `asymptCoeff_bounded`: uniform boundedness on bounded deviation sets.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3126–3486).

## Formalization notes

- Lines 3168–3171: `asymptCoeff_zero` proves the corrected $a_0$
  retaining $A(\bm{\zeta})/\prod_{j\in\mathcal{S}}(1-\zeta_j)$ and the $1/2$ factor in the
  Gaussian exponent.
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology


/-- Explicit real coefficient $a_k(\bm{d})$ at order $k$ and deviation vector $\bm{d}$, given as
the real part of the shifted-contour Gaussian integral (`arxiv.tex`, lines 3311–3316); by
conjugation symmetry under $\bm{s} \mapsto -\bm{s}$ the integral is already purely real. -/
noncomputable def asymptCoeff {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) : ℝ :=
  let H := B.cumulantHessian τ
  let C := MvPowerSeries.criticalSet τ
  let P := asymptTaylorPoly B A τ k dvec
  ((Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
    ∫ s : Fin d → ℝ,
      evalIPoly P (Complex.poleShift C s) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)).re

/-- Unfolding definition of `asymptCoeff`. -/
theorem asymptCoeff_def {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    asymptCoeff B A τ k dvec =
      let H := B.cumulantHessian τ
      let C := MvPowerSeries.criticalSet τ
      let P := asymptTaylorPoly B A τ k dvec
      ((Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        ∫ s : Fin d → ℝ,
          evalIPoly P (Complex.poleShift C s) *
            Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
              (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I)).re := by
  rfl

/-- Cubic Wick replacement $\phi_3^\star(\bm{u})$ from `\label{eq:replace_in_phi3t}`
(`arxiv.tex`, lines 3474–3485). -/
noncomputable def cubicWickTransform {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (u : MvPowerSeries.criticalSet τ → ℝ) : ℝ :=
  let H := B.cumulantHessian τ
  let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)
  ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
    B.cumulantThirdMoment τ j k l *
      (-μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l))

/-- Unfolding definition of `cubicWickTransform`. -/
theorem cubicWickTransform_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (u : MvPowerSeries.criticalSet τ → ℝ) :
    cubicWickTransform B τ u =
      let H := B.cumulantHessian τ
      let μ := H⁻¹.mulVec (MvPowerSeries.padFromCritical τ u)
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        B.cumulantThirdMoment τ j k l *
          (-μ j * μ k * μ l + (H⁻¹ k l * μ j + H⁻¹ j l * μ k + H⁻¹ j k * μ l)) := by
  rfl

/-! ### 2. Integrability, Reality, Leading Coefficient, Parity, and Boundedness -/

private lemma evalIPoly_eq_sum_support {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly P t = ∑ m ∈ P.support,
      (P.coeff m : ℂ) * Complex.I ^ (∑ j : Fin d, m j) * ∏ j : Fin d, t j ^ (m j) := by
  rw [evalIPoly_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have halg : (algebraMap ℝ ℂ) (P.coeff m) = (P.coeff m : ℂ) := rfl
  rw [halg]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- The polynomial-weighted shifted-contour Gaussian integrand is integrable whenever $H \succ 0$.
-/
theorem integrable_evalIPoly_ker {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun s : Fin d → ℝ ↦
      evalIPoly P (Complex.poleShift C s) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)) := by
  let ker : (Fin d → ℝ) → ℂ := fun s ↦
    Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
      (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
    ∏ j ∈ C, ((s j : ℂ) + Complex.I)
  have hint_m : ∀ m : Fin d →₀ ℕ, Integrable (fun s : Fin d → ℝ ↦
      (∏ j : Fin d, Complex.poleShift C s j ^ (m j)) * ker s) := fun m ↦ by
    have hdeg := Matrix.PosDef.integrable_prod_norm_poleShift_pow_mul_exp hH C m
    have hpole_cont : ∀ j : Fin d, Continuous (fun s : Fin d → ℝ ↦ Complex.poleShift C s j) :=
      fun j ↦ by
        simp_rw [Complex.poleShift_apply]
        exact (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const
    have hcont_ker : Continuous (fun s : Fin d → ℝ ↦
        (∏ j : Fin d, Complex.poleShift C s j ^ (m j)) * ker s) := by
      refine Continuous.mul (continuous_finsetProd _ fun j _ ↦ (hpole_cont j).pow _)
        (Continuous.div (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
          fun j _ ↦ continuous_finsetSum _ fun l _ ↦
            (continuous_const.mul (hpole_cont j)).mul (hpole_cont l))))
          (continuous_finsetProd _ fun j _ ↦
            (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const)
          fun s ↦ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
            simpa using congr_arg Complex.im h0)
    let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
    let K : ℝ := Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind))
    refine (hdeg.const_mul K).mono' hcont_ker.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_mul, norm_div, norm_prod, Complex.norm_exp, quadForm_poleShift_re H C s, norm_prod]
    have hden_ge1 : (1 : ℝ) ≤ ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖ := by
      calc (1 : ℝ) = ∏ _j ∈ C, (1 : ℝ) := by simp
        _ ≤ ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
            have him : |(1 : ℝ)| ≤ ‖((s j : ℂ) + Complex.I)‖ := by
              simpa using Complex.abs_im_le_norm ((s j : ℂ) + Complex.I)
            simpa using him
    calc (∏ j : Fin d, ‖Complex.poleShift C s j ^ (m j)‖) *
          (Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) -
            (1 / 2 : ℝ) * dotProduct s (H.mulVec s)) / ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖)
        ≤ (∏ j : Fin d, ‖Complex.poleShift C s j‖ ^ (m j)) *
            (Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) -
              (1 / 2 : ℝ) * dotProduct s (H.mulVec s)) / 1) := by
          gcongr; simp [norm_pow]
      _ = K * ((∏ j : Fin d, ‖Complex.poleShift C s j‖ ^ (m j)) *
            Real.exp (-(dotProduct s (H.mulVec s)) / 2)) := by
          rw [div_one, sub_eq_add_neg, Real.exp_add]
          rw [show -((1 / 2 : ℝ) * dotProduct s (H.mulVec s)) =
              -(dotProduct s (H.mulVec s)) / 2 by ring]
          dsimp only [K]; ring
  have hsplit : (fun s : Fin d → ℝ ↦ evalIPoly P (Complex.poleShift C s) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)) =
      fun s ↦ ∑ m ∈ P.support, ((P.coeff m : ℝ) : ℂ) * Complex.I ^ (∑ j : Fin d, m j) *
        ((∏ j : Fin d, Complex.poleShift C s j ^ (m j)) * ker s) := by
    ext s; rw [evalIPoly_eq_sum_support, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ by dsimp only [ker]; ring
  rw [hsplit]
  classical
  induction P.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((hint_m a).const_mul _).add ih

/-- The complex shifted-contour integral defining `asymptCoeff` is purely real. -/
theorem asymptCoeff_complex_eq_integral {d : ℕ}
    (B A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    ((asymptCoeff B A τ k dvec : ℝ) : ℂ) =
      (Complex.I ^ (MvPowerSeries.criticalSet τ).card / ((2 * Real.pi : ℂ) ^ d)) *
        ∫ s : Fin d → ℝ,
          evalIPoly (asymptTaylorPoly B A τ k dvec) (Complex.poleShift (criticalSet τ) s) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
            (B.cumulantHessian τ j l : ℂ) *
              Complex.poleShift (criticalSet τ) s j *
              Complex.poleShift (criticalSet τ) s l) /
          ∏ j ∈ MvPowerSeries.criticalSet τ, ((s j : ℂ) + Complex.I) := by
  set H := B.cumulantHessian τ
  set C := MvPowerSeries.criticalSet τ
  set P := asymptTaylorPoly B A τ k dvec
  let Φ : (Fin d → ℝ) → ℂ := fun s ↦
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
      evalIPoly P (Complex.poleShift C s) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
        (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
      ∏ j ∈ C, ((s j : ℂ) + Complex.I)
  have hΦ_neg : ∀ s : Fin d → ℝ, Φ (-s) = starRingEnd ℂ (Φ s) := fun s ↦ by
    have hIpole : ∀ j : Fin d,
        Complex.I * Complex.poleShift C (-s) j =
          starRingEnd ℂ (Complex.I * Complex.poleShift C s j) := fun j ↦ by
      simp only [Complex.poleShift_apply, Pi.neg_apply, Complex.ofReal_neg, map_mul,
        Complex.conj_I, map_add, Complex.conj_ofReal]
      split_ifs <;> simp [Complex.conj_I]; ring
    have hpole_conj : ∀ j : Fin d,
        Complex.poleShift C (-s) j = -(starRingEnd ℂ (Complex.poleShift C s j)) := fun j ↦ by
      simp only [Complex.poleShift_apply, Pi.neg_apply, Complex.ofReal_neg, map_add,
        Complex.conj_ofReal]
      split_ifs <;> simp [Complex.conj_I]; ring
    have heval_conj : evalIPoly P (Complex.poleShift C (-s)) =
        starRingEnd ℂ (evalIPoly P (Complex.poleShift C s)) := by
      simp only [evalIPoly_def, MvPolynomial.eval₂_eq']
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, map_prod]
      congr 1
      · rw [Complex.coe_algebraMap, Complex.conj_ofReal]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_pow, hIpole j]
    have hexp_conj :
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C (-s) j * Complex.poleShift C (-s) l) =
        starRingEnd ℂ (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l)) := by
      rw [← Complex.exp_conj]; congr 1
      rw [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_mul, Complex.conj_ofReal, hpole_conj j, hpole_conj l]; ring
    have hprod_conj :
        Complex.I ^ C.card / (∏ j ∈ C, ((-s j : ℂ) + Complex.I)) =
        starRingEnd ℂ (Complex.I ^ C.card / (∏ j ∈ C, ((s j : ℂ) + Complex.I))) := by
      rw [← Finset.prod_const (b := Complex.I) (s := C), ← Finset.prod_div_distrib,
        ← Finset.prod_div_distrib, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_div₀, Complex.conj_I, map_add, Complex.conj_ofReal, Complex.conj_I]
      have hne1 : (-s j : ℂ) + Complex.I ≠ 0 := fun h ↦ by
        simpa using congr_arg Complex.im h
      have hne2 : (s j : ℂ) - Complex.I ≠ 0 := fun h ↦ by
        simpa using congr_arg Complex.im h
      rw [← sub_eq_add_neg, div_eq_div_iff hne1 hne2]; ring
    have h2pi_conj : starRingEnd ℂ ((2 * Real.pi : ℂ) ^ d) = (2 * Real.pi : ℂ) ^ d := by
      rw [map_pow, map_mul, map_ofNat, Complex.conj_ofReal]
    have hΦ_eq : ∀ u : Fin d → ℝ, Φ u =
        (Complex.I ^ C.card / ∏ j ∈ C, ((u j : ℂ) + Complex.I)) *
          evalIPoly P (Complex.poleShift C u) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
            (H j l : ℂ) * Complex.poleShift C u j * Complex.poleShift C u l) /
          ((2 * Real.pi : ℂ) ^ d) := fun u ↦ by dsimp [Φ]; ring
    rw [hΦ_eq (-s), show (fun j : Fin d ↦ ((-s) j : ℂ) + Complex.I) =
      fun j ↦ (-s j : ℂ) + Complex.I by ext j; simp, hprod_conj, heval_conj, hexp_conj]
    rw [← h2pi_conj, ← map_mul, ← map_mul, ← map_div₀, ← hΦ_eq s]
  have hint_eq : (∫ s : Fin d → ℝ, Φ s) = starRingEnd ℂ (∫ s : Fin d → ℝ, Φ s) := by
    calc (∫ s : Fin d → ℝ, Φ s)
        = ∫ s : Fin d → ℝ, Φ (-s) := (MeasureTheory.integral_neg_eq_self Φ volume).symm
      _ = ∫ s : Fin d → ℝ, starRingEnd ℂ (Φ s) :=
          integral_congr_ae (Eventually.of_forall hΦ_neg)
      _ = starRingEnd ℂ (∫ s : Fin d → ℝ, Φ s) := integral_conj
  have him : (∫ s : Fin d → ℝ, Φ s).im = 0 := by
    have h := congr_arg Complex.im hint_eq
    simp only [Complex.conj_im] at h
    linarith
  have hre : ((∫ s : Fin d → ℝ, Φ s).re : ℂ) = ∫ s : Fin d → ℝ, Φ s :=
    Complex.ext rfl (by simp [him])
  have hpall : (∫ s : Fin d → ℝ, Φ s) =
      (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        ∫ s : Fin d → ℝ,
          evalIPoly P (Complex.poleShift C s) *
            Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
              (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp [Φ]; ring)
  have hre_eq : asymptCoeff B A τ k dvec = (∫ s : Fin d → ℝ, Φ s).re := by
    rw [asymptCoeff_def]; dsimp only
    exact congr_arg Complex.re hpall.symm
  rw [hre_eq, hre, hpall]

/-- Explicit leading coefficient $a_0$ (`\label{th:asympt_expansion}`, corrected from the display
in `arxiv.tex` lines 3168–3171 to retain the prefactor $A(\bm{\zeta}) / \prod_{j\in\mathcal{S}}
(1-\zeta_j)$ and the factor $1/2$ in the Gaussian exponent). -/
theorem asymptCoeff_zero {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
    {τ : Fin d → ℝ} (hH : (B.cumulantHessian τ).PosDef) (dvec : Fin d → ℝ) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    asymptCoeff B A τ 0 dvec =
      (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)) *
      (1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
      MvPowerSeries.gaussianOrthantIntegral M := by
  intro ζ S H M
  apply Complex.ofReal_injective
  rw [asymptCoeff_complex_eq_integral, asymptTaylorPoly_zero]
  let c₀ : ℝ := A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)
  have heval : ∀ s : Fin d → ℝ,
      evalIPoly (MvPolynomial.C (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)))
        (Complex.poleShift (criticalSet τ) s) = (c₀ : ℂ) := fun s ↦ by
    rw [evalIPoly_def, MvPolynomial.eval₂_C]; rfl
  have hmul : (∫ s : Fin d → ℝ,
      evalIPoly (MvPolynomial.C (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)))
        (Complex.poleShift (criticalSet τ) s) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift (criticalSet τ) s j *
            Complex.poleShift (criticalSet τ) s l) /
        ∏ j ∈ MvPowerSeries.criticalSet τ, ((s j : ℂ) + Complex.I)) =
      (c₀ : ℂ) * ∫ s : Fin d → ℝ,
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift (criticalSet τ) s j *
            Complex.poleShift (criticalSet τ) s l) /
        ∏ j ∈ MvPowerSeries.criticalSet τ, ((s j : ℂ) + Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [heval s]; ring)
  dsimp only [H] at hmul ⊢
  rw [hmul, ← mul_left_comm (c₀ : ℂ), hH.integral_cexp_poleShift_div_prod (criticalSet τ)]
  simp only [Complex.ofReal_mul, c₀, M, gaussianOrthantIntegral_def, criticalInvSubmatrix_def]
  ring

/-- Odd-order vanishing when $\mathcal{C} = \emptyset$ (`\label{th:asympt_expansion}`,
`arxiv.tex` lines 3175–3176): in the purely subcritical regime, $a_{k,n} = 0$ for all odd $k$. -/
theorem asymptCoeff_odd_eq_zero_of_criticalSet_empty {d : ℕ}
    (B A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ)
    (hC : MvPowerSeries.criticalSet τ = ∅) {k : ℕ} (hk : Odd k) (dvec : Fin d → ℝ) :
    asymptCoeff B A τ k dvec = 0 := by
  apply Complex.ofReal_injective
  rw [asymptCoeff_complex_eq_integral, Complex.ofReal_zero]
  set H := B.cumulantHessian τ
  set P := asymptTaylorPoly B A τ k dvec
  let f : (Fin d → ℝ) → ℂ := fun s ↦
    evalIPoly P (Complex.poleShift ∅ s) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
        (H j l : ℂ) * Complex.poleShift ∅ s j * Complex.poleShift ∅ s l) / 1
  have hodd_eval : ∀ s : Fin d → ℝ,
      evalIPoly P (Complex.poleShift ∅ (-s)) = -evalIPoly P (Complex.poleShift ∅ s) := fun s ↦ by
    rw [evalIPoly_eq_sum_support, evalIPoly_eq_sum_support, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hpar := asymptTaylorPoly_mem_support_parity B A τ k dvec m hm
    have hodd_m : Odd (∑ j : Fin d, m j) := by
      rcases hk with ⟨q, rfl⟩
      exact ⟨(∑ j : Fin d, m j) / 2, by omega⟩
    have hprod : (∏ j : Fin d, Complex.poleShift ∅ (-s) j ^ (m j)) =
        (-1 : ℂ) ^ (∑ j : Fin d, m j) * ∏ j : Fin d, Complex.poleShift ∅ s j ^ (m j) := by
      have hp : ∀ j : Fin d, Complex.poleShift ∅ (-s) j = -Complex.poleShift ∅ s j := fun j ↦ by
        simp
      have hterm : ∀ j : Fin d, Complex.poleShift ∅ (-s) j ^ (m j) =
          (-1 : ℂ) ^ (m j) * Complex.poleShift ∅ s j ^ (m j) := fun j ↦ by
        rw [hp j, neg_eq_neg_one_mul, mul_pow]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod, hodd_m.neg_one_pow]; ring
  have hf_odd : ∀ s : Fin d → ℝ, f (-s) = -f s := fun s ↦ by
    dsimp only [f]
    rw [hodd_eval s]
    have hquad : (∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift ∅ (-s) j * Complex.poleShift ∅ (-s) l) =
        ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift ∅ s j * Complex.poleShift ∅ s l := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp
    rw [hquad]; ring
  have hint_zero : (∫ s : Fin d → ℝ, f s) = 0 := by
    have h1 : (∫ s : Fin d → ℝ, f s) = ∫ s : Fin d → ℝ, f (-s) :=
      (MeasureTheory.integral_neg_eq_self f volume).symm
    have h2 : (∫ s : Fin d → ℝ, f (-s)) = -(∫ s : Fin d → ℝ, f s) := by
      rw [show (fun s ↦ f (-s)) = fun s ↦ -f s from funext hf_odd, integral_neg]
    have h3 : (∫ s : Fin d → ℝ, f s) = -(∫ s : Fin d → ℝ, f s) := h1.trans h2
    have h4 : (2 : ℂ) * (∫ s : Fin d → ℝ, f s) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
  simp_rw [hC, Finset.prod_empty]
  change _ * (∫ s : Fin d → ℝ, f s) = 0
  rw [hint_zero, mul_zero]

/-! ### 3. Superpolynomial Decay and Gaussian-Weighted Polynomial Integrability -/

private lemma pow_le_const_mul_exp_sq {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∃ K ≥ 0, ∀ x : ℝ, 0 ≤ x → (x + 2) ^ M ≤ K * Real.exp (c * x ^ 2) := by
  let a : ℝ := c / 2
  have ha : 0 < a := by positivity
  let K : ℝ := (4 : ℝ) ^ M * (1 + (M.factorial : ℝ) / a ^ M)
  refine ⟨K, by positivity, fun x hx ↦ ?_⟩
  have h1 : (x + 2) ^ M ≤ (4 : ℝ) ^ M * (1 + x ^ (2 * M)) := by
    by_cases hx1 : x ≤ 1
    · have hle : x + 2 ≤ 4 := by linarith
      calc (x + 2) ^ M ≤ (4 : ℝ) ^ M := pow_le_pow_left₀ (by linarith) hle M
        _ ≤ (4 : ℝ) ^ M * (1 + x ^ (2 * M)) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx (2 * M)])
    · push Not at hx1
      have hle : x + 2 ≤ 4 * x ^ 2 := by nlinarith
      calc (x + 2) ^ M ≤ (4 * x ^ 2) ^ M := pow_le_pow_left₀ (by linarith) hle M
        _ = (4 : ℝ) ^ M * x ^ (2 * M) := by rw [mul_pow, ← pow_mul]
        _ ≤ (4 : ℝ) ^ M * (1 + x ^ (2 * M)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp_ge : (a * x ^ 2) ^ M / (M.factorial : ℝ) ≤ Real.exp (a * x ^ 2) :=
    Real.pow_div_factorial_le_exp (a * x ^ 2) (by positivity) M
  have hpow2 : x ^ (2 * M) ≤ ((M.factorial : ℝ) / a ^ M) * Real.exp (a * x ^ 2) := by
    have hfac : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have haM : (0 : ℝ) < a ^ M := pow_pos ha M
    have hmul : a ^ M * x ^ (2 * M) ≤ (M.factorial : ℝ) * Real.exp (a * x ^ 2) := by
      have hpow_eq : (a * x ^ 2) ^ M = a ^ M * x ^ (2 * M) := by
        rw [mul_pow, ← pow_mul]
      rw [hpow_eq, div_le_iff₀ hfac] at hexp_ge
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ haM]
    linarith
  have h1_le : (1 : ℝ) ≤ Real.exp (a * x ^ 2) := Real.one_le_exp (by positivity)
  have hexp_mono : Real.exp (a * x ^ 2) ≤ Real.exp (c * x ^ 2) :=
    Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith [sq_nonneg x])
  calc (x + 2) ^ M ≤ (4 : ℝ) ^ M * (1 + x ^ (2 * M)) := h1
    _ ≤ (4 : ℝ) ^ M * (Real.exp (a * x ^ 2) +
          ((M.factorial : ℝ) / a ^ M) * Real.exp (a * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_le hpow2) (by positivity)
    _ = K * Real.exp (a * x ^ 2) := by dsimp only [K]; ring
    _ ≤ K * Real.exp (c * x ^ 2) := mul_le_mul_of_nonneg_left hexp_mono (by positivity)

/-- Gaussian norm-squared decay is integrable on `Fin d → ℝ` for `d ≥ 1` and `c > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : Fin d → ℝ ↦ Real.exp (-c * ‖s‖ ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let H_diag : Matrix (Fin d) (Fin d) ℝ := (2 * c / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH_pos : H_diag.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [H_diag, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm],
      fun x hx ↦ by
        simp only [H_diag, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct,
          Pi.smul_apply, smul_eq_mul]
        have hsum_eq : ∑ j : Fin d, x j * (2 * c / (d : ℝ) * x j) =
            (2 * c / (d : ℝ)) * ∑ j : Fin d, x j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_eq]
        refine mul_pos (by positivity) ?_
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, x j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hx (funext h)
        exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
          ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩⟩
  have hdiag_int := hH_pos.integrable_exp_neg_dotProduct_mulVec_div_two
  refine hdiag_int.mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hdot : dotProduct s (H_diag.mulVec s) / 2 = (c / (d : ℝ)) * ∑ j : Fin d, s j ^ 2 := by
    simp only [H_diag, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul]
    have hterm : ∀ j : Fin d, s j * (2 * c / (d : ℝ) * s j) = (2 * c / (d : ℝ)) * s j ^ 2 :=
      fun j ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [neg_div, hdot]
  have hsum_le : (∑ j : Fin d, s j ^ 2) ≤ (d : ℝ) * ‖s‖ ^ 2 := by
    calc (∑ j : Fin d, s j ^ 2) ≤ ∑ _j : Fin d, ‖s‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (s j)]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm s j) 2
      _ = (d : ℝ) * ‖s‖ ^ 2 := by simp
  have hle : (∑ j : Fin d, s j ^ 2) / (d : ℝ) ≤ ‖s‖ ^ 2 :=
    (div_le_iff₀ hd_pos).mpr (by linarith)
  have hdiv : (c / (d : ℝ)) * ∑ j : Fin d, s j ^ 2 = c * ((∑ j : Fin d, s j ^ 2) / (d : ℝ)) := by
    ring
  rw [hdiv]; nlinarith

/-- Polynomial-weighted Gaussian norm-squared decay is integrable on `Fin d → ℝ`. -/
theorem integrable_norm_add_pow_mul_exp_neg_sq {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    (M : ℕ) :
    Integrable (fun s : Fin d → ℝ ↦ (‖s‖ + 2) ^ M * Real.exp (-c * ‖s‖ ^ 2)) := by
  obtain ⟨K, hK_nn, hK⟩ := pow_le_const_mul_exp_sq (show 0 < c / 2 by positivity) M
  have hcont : Continuous (fun s : Fin d → ℝ ↦ (‖s‖ + 2) ^ M * Real.exp (-c * ‖s‖ ^ 2)) :=
    ((continuous_norm.add continuous_const).pow M).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  refine ((integrable_exp_neg_mul_norm_sq hd (show 0 < c / 2 by positivity)).const_mul K).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  calc (‖s‖ + 2) ^ M * Real.exp (-c * ‖s‖ ^ 2)
      ≤ (K * Real.exp (c / 2 * ‖s‖ ^ 2)) * Real.exp (-c * ‖s‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hK ‖s‖ (norm_nonneg s)) (Real.exp_pos _).le
    _ = K * Real.exp (-(c / 2) * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Norm bound `‖poleShift C s‖ ≤ ‖s‖ + 1`. -/
theorem norm_poleShift_le_norm_add_one {d : ℕ} (C : Finset (Fin d)) (s : Fin d → ℝ) :
    ‖Complex.poleShift C s‖ ≤ ‖s‖ + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg s])]
  intro j
  rw [Complex.poleShift_apply]
  split_ifs
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_I]
    linarith [norm_le_pi_norm s j]
  · rw [add_zero, Complex.norm_real]
    linarith [norm_le_pi_norm s j]

/-- Uniform boundedness of `asymptCoeff` on bounded deviation balls `‖dvec‖ ≤ D`
(`\label{th:asympt_expansion}`, `arxiv.tex` line 3138). -/
theorem asymptCoeff_bounded {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
    {τ : Fin d → ℝ} (hH : (B.cumulantHessian τ).PosDef) (k : ℕ) {D : ℝ} (_hD : 0 ≤ D) :
    ∃ M ≥ 0, ∀ dvec : Fin d → ℝ, ‖dvec‖ ≤ D → |asymptCoeff B A τ k dvec| ≤ M := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨|asymptCoeff B A τ k 0|, abs_nonneg _, fun dvec _ ↦ ?_⟩
    rw [Subsingleton.elim dvec 0]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    obtain ⟨L, hL_nn, hL_bd⟩ := asymptTaylorPoly_coeff_abs_sum_le B A τ k D
    obtain ⟨c_H, hcH_pos, hcH_bd⟩ := posDef_lower_bound hH
    set C := MvPowerSeries.criticalSet τ
    set H := B.cumulantHessian τ
    let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
    let K_H : ℝ := Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind))
    let g : (Fin d → ℝ) → ℝ := fun s ↦ (‖s‖ + 2) ^ (3 * k) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)
    have hg_int : Integrable g := integrable_norm_add_pow_mul_exp_neg_sq hd (by positivity) (3 * k)
    let M : ℝ := (1 / (2 * Real.pi) ^ d) * (L * K_H * ∫ s : Fin d → ℝ, g s)
    refine ⟨M, mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg fun s ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)),
      fun dvec hdvec ↦ ?_⟩
    have hre_le : |asymptCoeff B A τ k dvec| = ‖((asymptCoeff B A τ k dvec : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hre_le, asymptCoeff_complex_eq_integral, norm_mul, norm_div, norm_pow, Complex.norm_I,
      one_pow, norm_pow, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ s : Fin d → ℝ,
        ‖evalIPoly (asymptTaylorPoly B A τ k dvec) (Complex.poleShift C s) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
            (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
          ∏ j ∈ C, ((s j : ℂ) + Complex.I)‖ ≤ L * K_H * g s := fun s ↦ by
      rw [norm_div, norm_mul, Complex.norm_exp, quadForm_poleShift_re H C s, norm_prod]
      have hden_ge1 : (1 : ℝ) ≤ ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖ := by
        calc (1 : ℝ) = ∏ _j ∈ C, (1 : ℝ) := by simp
          _ ≤ ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
              simpa using Complex.abs_im_le_norm ((s j : ℂ) + Complex.I)
      have hP_bd : ‖evalIPoly (asymptTaylorPoly B A τ k dvec) (Complex.poleShift C s)‖ ≤
          L * (‖s‖ + 2) ^ (3 * k) := by
        have h1 := norm_evalIPoly_le (asymptTaylorPoly_mem_support_deg_le B A τ k dvec)
          (Complex.poleShift C s)
        have h2 : ‖Complex.poleShift C s‖ + 1 ≤ ‖s‖ + 2 := by
          linarith [norm_poleShift_le_norm_add_one C s]
        have hL_dvec : polyL1Norm (asymptTaylorPoly B A τ k dvec) ≤ L := by
          rw [polyL1Norm_def]
          exact hL_bd dvec fun j ↦ (norm_le_pi_norm dvec j).trans hdvec
        calc _ ≤ polyL1Norm (asymptTaylorPoly B A τ k dvec) * (‖s‖ + 2) ^ (3 * k) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) h2 (3 * k)) (polyL1Norm_nonneg _))
          _ ≤ L * (‖s‖ + 2) ^ (3 * k) :=
              mul_le_mul_of_nonneg_right hL_dvec (by positivity)
      have hexp_bd : Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) -
            (1 / 2 : ℝ) * dotProduct s (H.mulVec s)) ≤ K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        have hq : c_H * ‖s‖ ^ 2 ≤ dotProduct s (H.mulVec s) :=
          (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq' s) hcH_pos.le).trans (hcH_bd s)
        linarith
      calc _ ≤ (L * (‖s‖ + 2) ^ (3 * k)) * (K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) / 1 := by
            gcongr
        _ = L * K_H * g s := by dsimp only [g]; ring
    calc ‖∫ s : Fin d → ℝ, _‖
        ≤ ∫ s : Fin d → ℝ, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s : Fin d → ℝ, L * K_H * g s :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hg_int.const_mul (L * K_H)) (Eventually.of_forall hpt)
      _ = L * K_H * ∫ s : Fin d → ℝ, g s := integral_const_mul _ _

end Papers.arxiv_2505_06028

end
