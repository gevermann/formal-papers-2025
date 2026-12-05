module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Rajat Subhra Hazra,
   Diego Garlaschelli, "Spectra of random graphs with discrete scale invariance",
   arXiv:2509.12407, https://arxiv.org/abs/2509.12407. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12407.LogarithmicSpiral
public import Papers.arxiv_2509_12407.SpectralNorm

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Stationary Frequencies, Vertical Stirling Outlier Cutoff, and Log-Periodic Eigenvectors

This module formalizes the unwrapped Weierstrass phase series, stationary-phase frequency
approximation, vertical Stirling exponential decay of outlier eigenvalues, `O(log n)`
effective-rank outlier cutoff, log-periodic outlier eigenvector formulas, and the end-to-end `√n`
bulk-versus-outlier scale comparison for the Multi-Scale Model (MSM) in the infinite-mean Pareto
regime `0 < α < 1` (`arXiv:2509.12407`, `IDRM.tex`, main-text
Sections "Next eigenvalues", "Next eigenvectors", and "Bulk of the spectrum" and Supplementary
Information Sections "Estimation of `ω_α`", "Exponential decay of the prefactor of the leading
eigenvalues", and "Eigenvectors", proved under standard Lean axioms):

1. **Unwrapped Weierstrass phase series, stationary frequency `ω_α`, and linear approximation**:
   vertical-line argument derivatives `hasDerivAt_arg_add_mul_I`,
   `hasDerivAt_arg_Gamma_vertical`, Gauss series decomposition `hasSum_re_digamma_vertical` and
   `hasDerivAt_arg_Gamma_vertical_series` for `Re ψ(-α / 2 + i ω)`, the unwrapped phase series
   `msmGammaPhaseSeries`, its convergence (`summable_msmGammaPhaseSeries_term`), derivative
   `hasDerivAt_msmGammaPhaseSeries`, exact polar decomposition
   `Gamma_msm_eq_norm_mul_exp_msmGammaPhaseSeries`, principal-branch agreement
   `arg_Gamma_msm_eq_msmGammaPhaseSeries` and `exists_pos_arg_Gamma_msm_eq_msmGammaPhaseSeries`,
   the zeroth-order stationary point `omegaApprox α = √((α / 2) (1 / γ - α / 2))`
   (`omegaApprox_pos`, `omegaApprox_spec`, `eq_omegaApprox_of_nonneg`), and the linear plateau
   approximation `approxFreq α n k φ = α (k π + φ) / log n` (`approxFreq_spec`,
   `eq_approxFreq_iff`).
2. **Vertical Stirling exponential decay and `O(log n)` outlier cutoff**:
   vertical Stirling asymptotic `tendsto_norm_Gamma_msm_div` along `Re s = -α / 2`, two-sided
   comparability bounds `exists_norm_Gamma_msm_bounds` on `ω ≥ 1`, explicit `approxFreq`
   substitutions `exists_norm_Gamma_approxFreq_bounds`, `tendsto_norm_Gamma_approxFreq_div`, and
   `tendsto_eigenvalue_prefactor_approxFreq_div`, uniform cutoff threshold
   `exists_cutoff_norm_Gamma_le`, and the logarithmic outlier index bound
   `outlier_index_lt_of_cutoff`.
3. **Log-periodic outlier eigenvector entries, hub-scaled repairs, and counterexamples**:
   `msmEigenvecEntry α ω n j = msmEigenfn α ω (detParetoWeight α n j)`, exact equivalences
   `msmEigenvecEntry_eq_eigenvec` and `msmEigenvecEntry_eq_Seq_eigenvec`, repaired eigenvalue-
   and hub-scaled formulas `msmEigenvecEntry_eq_repaired`, `msmEigenvecEntry_one_eq_repaired`,
   and `msmEigenvecEntry_eq_first_mul_cos`, and explicit counterexamples refuting the three
   transcription discrepancies in the Supplementary Information eigenvector formulas directly on
   admissible frequencies with `n ≥ 2`.
4. **End-to-end bulk-versus-outlier `√n` scale synthesis (`msm_bulk_vs_outlier_scale`)**:
   uniting the `Θ(√n)` principal and spiral outlier scale (`principalEigenvalue`,
   `msmSpiralPlus` at `IsAdmissibleFreq`), the universal `O(√n)` expected noise spectral-norm
   envelope (`integral_opNorm_msmNoiseMatrix_le_sqrt_n`), and the `O(log n)` outlier count bound.

## Main declarations

- `Papers.arxiv_2509_12407.hasDerivAt_arg_add_mul_I`,
  `Papers.arxiv_2509_12407.hasDerivAt_arg_Gamma_vertical`,
  `Papers.arxiv_2509_12407.hasSum_re_digamma_vertical`,
  `Papers.arxiv_2509_12407.hasDerivAt_arg_Gamma_vertical_series`,
  `Papers.arxiv_2509_12407.msmGammaPhaseSeries`,
  `Papers.arxiv_2509_12407.summable_msmGammaPhaseSeries_term`,
  `Papers.arxiv_2509_12407.hasDerivAt_msmGammaPhaseSeries`,
  `Papers.arxiv_2509_12407.Gamma_msm_eq_norm_mul_exp_msmGammaPhaseSeries`,
  `Papers.arxiv_2509_12407.arg_Gamma_msm_eq_msmGammaPhaseSeries`,
  `Papers.arxiv_2509_12407.exists_pos_arg_Gamma_msm_eq_msmGammaPhaseSeries`,
  `Papers.arxiv_2509_12407.omegaApprox`, `Papers.arxiv_2509_12407.approxFreq`.
- `Papers.arxiv_2509_12407.tendsto_norm_Gamma_msm_div`,
  `Papers.arxiv_2509_12407.exists_norm_Gamma_msm_bounds`,
  `Papers.arxiv_2509_12407.exists_norm_Gamma_approxFreq_bounds`,
  `Papers.arxiv_2509_12407.tendsto_norm_Gamma_approxFreq_div`,
  `Papers.arxiv_2509_12407.tendsto_eigenvalue_prefactor_approxFreq_div`,
  `Papers.arxiv_2509_12407.exists_cutoff_norm_Gamma_le`,
  `Papers.arxiv_2509_12407.outlier_index_lt_of_cutoff`.
- `Papers.arxiv_2509_12407.msmEigenvecEntry`,
  `Papers.arxiv_2509_12407.msmEigenvecEntry_eq_eigenvec`,
  `Papers.arxiv_2509_12407.msmEigenvecEntry_eq_Seq_eigenvec`,
  `Papers.arxiv_2509_12407.msmEigenvecEntry_eq_repaired`,
  `Papers.arxiv_2509_12407.msmEigenvecEntry_one_eq_repaired`,
  `Papers.arxiv_2509_12407.msmEigenvecEntry_eq_first_mul_cos`.
- `Papers.arxiv_2509_12407.counterexample_eigenvec_missing_inv_alpha`,
  `Papers.arxiv_2509_12407.counterexample_eigenvec_spurious_sign`,
  `Papers.arxiv_2509_12407.counterexample_eigenvec_spurious_I`.
- `Papers.arxiv_2509_12407.msm_bulk_vs_outlier_scale`.

## Source correspondence

Corresponds to `IDRM.tex`:
- `\label{sollazzo}`, `\label{Seq:ciotolona}` (`lines 330–335`, `680–747`):
  `hasDerivAt_arg_add_mul_I`, `hasDerivAt_arg_Gamma_vertical`, `hasSum_re_digamma_vertical`,
  `hasDerivAt_arg_Gamma_vertical_series`, `msmGammaPhaseSeries`,
  `summable_msmGammaPhaseSeries_term`, `hasDerivAt_msmGammaPhaseSeries`,
  `Gamma_msm_eq_norm_mul_exp_msmGammaPhaseSeries`, `arg_Gamma_msm_eq_msmGammaPhaseSeries`,
  `exists_pos_arg_Gamma_msm_eq_msmGammaPhaseSeries`, `omegaApprox`, `omegaApprox_pos`,
  `omegaApprox_spec`, `eq_omegaApprox_of_nonneg`, `approxFreq`, `approxFreq_spec`,
  `eq_approxFreq_iff`.
- `\label{eq:lampredotto}`, `\label{eq:upperbound}`
  (`lines 380–407`, `759–792`): `tendsto_norm_Gamma_msm_div`, `exists_norm_Gamma_msm_bounds`,
  `exists_norm_Gamma_approxFreq_bounds`, `tendsto_norm_Gamma_approxFreq_div`,
  `tendsto_eigenvalue_prefactor_approxFreq_div`, `exists_cutoff_norm_Gamma_le`,
  `outlier_index_lt_of_cutoff`, `msm_bulk_vs_outlier_scale`.
- `\label{eq:eigenf3}`, `\label{Seq:eigenvec4}` (`lines 350–368`, `992–1016`):
  `msmEigenvecEntry`, `msmEigenvecEntry_eq_eigenvec`, `msmEigenvecEntry_eq_Seq_eigenvec`,
  `msmEigenvecEntry_eq_repaired`, `msmEigenvecEntry_one_eq_repaired`,
  `msmEigenvecEntry_eq_first_mul_cos`, `counterexample_eigenvec_missing_inv_alpha`,
  `counterexample_eigenvec_spurious_sign`, `counterexample_eigenvec_spurious_I`.

## Formalization Notes

1. Equations `\eqref{Seq:eigenvec2}`–`\eqref{Seq:eigenvec4}` (`IDRM.tex`, lines 1005–1014) contain
   three algebraic discrepancies relative to the exact derivation in `\eqref{eq:eigenvec}` and
   `\eqref{Seq:eigenvec}`:
   - Missing `1 / α` factor: `\eqref{Seq:eigenvec2}` and `\eqref{Seq:eigenvec3}` omit the factor
     `1 / α` coming from `λ_k / α = -√n Γ(-α / 2 - i ω_k) exp(i (ω_k / α) ln n)`
     (`counterexample_eigenvec_missing_inv_alpha`).
   - Spurious `(-1)^{k + 1}` sign factor: `\eqref{Seq:eigenvec2}` and `\eqref{Seq:eigenvec3}`
     multiply `λ_k` by `(-1)^{k + 1}`, which reverses the sign of `v_k^{(1)}` at every even mode
     `k` (`counterexample_eigenvec_spurious_sign`).
   - Imaginary unit inside cosine: `\eqref{Seq:eigenvec2}` and `\eqref{Seq:eigenvec4}` write
     `cos((i ω_k / α) ln j) = cosh((ω_k / α) ln j)` in place of
     `Re(j^{i ω_k / α}) = cos((ω_k / α) ln j)` (`counterexample_eigenvec_spurious_I`).
   The sharp repaired identities are proved in `msmEigenvecEntry_eq_repaired`,
   `msmEigenvecEntry_one_eq_repaired`, and `msmEigenvecEntry_eq_first_mul_cos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

/-! ### 1. Stationary Frequency `ω_α` and Linear Frequency Approximation -/

private lemma neg_half_alpha_sub_mul_I_ne_zero {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    (-(α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp at hre; linarith

private lemma neg_half_alpha_add_mul_I_ne_neg_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ω : ℝ)
    (m : ℕ) : (-(α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I ≠ -(m : ℂ) := by
  intro h
  have hre : -(α / 2) = -(m : ℝ) := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.natCast_re]
      using congrArg Complex.re h
  rcases m with _ | m
  · simp only [Nat.cast_zero, neg_zero] at hre; linarith
  · linarith [show (1 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast Nat.succ_pos m]

private lemma neg_half_alpha_add_mul_I_add_one_ne_neg_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ω : ℝ) (m : ℕ) : (-(α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I + 1 ≠ -(m : ℂ) := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.one_re,
    Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ofReal_rpow_cpow {a b : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a ^ b : ℝ) : ℂ) ^ z = (a : ℂ) ^ ((b : ℂ) * z) := by
  have hne1 : ((a ^ b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne'
  rw [Complex.cpow_def_of_ne_zero hne1,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (Real.rpow_pos_of_pos ha b).le, Real.log_rpow ha,
    ← Complex.ofReal_log ha.le]
  congr 1; push_cast; ring

private lemma hasDerivAt_arg_comp {f : ℝ → ℂ} {f' : ℂ} {ω : ℝ}
    (hf : HasDerivAt f f' ω) (hsp : f ω ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ ↦ (f t).arg) (f' / f ω).im ω := by
  simpa only [Function.comp_def, Complex.log_im, Complex.imCLM_apply] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ω (hf.clog_real hsp)

/-- Derivative of `t ↦ arg (a + i t)` at `ω` whenever `a + i ω ∈ Complex.slitPlane`
(`0 < a ∨ ω ≠ 0`). -/
theorem hasDerivAt_arg_add_mul_I {a ω : ℝ} (h : 0 < a ∨ ω ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Complex.arg ((a : ℂ) + (t : ℂ) * Complex.I))
      (a / (a ^ 2 + ω ^ 2)) ω := by
  have hsp : (a : ℂ) + (ω : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; simpa using h
  have hline : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) Complex.I ω := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (a : ℂ)
  convert hasDerivAt_arg_comp hline hsp using 1
  rw [Complex.div_im]; simp [Complex.normSq_apply]; ring

/-- Derivative of `t ↦ arg (Γ(-α / 2 + i t))` along the vertical line `Re s = -α / 2` in the slit
plane, equal to `Re ψ(-α / 2 + i ω)`. -/
theorem hasDerivAt_arg_Gamma_vertical {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsp : Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ ↦ Complex.arg (Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)))
      (Complex.digamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)).re ω := by
  have hdiff_G := (Complex.differentiableAt_Gamma _
    (neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 ω)).hasDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (-(α / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) Complex.I ω := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (-(α / 2 : ℝ) : ℂ)
  have hder := hasDerivAt_arg_comp (hdiff_G.comp ω hline) hsp
  dsimp only [Function.comp_def] at hder; convert hder using 1
  rw [Complex.digamma_def, logDeriv_apply, mul_div_right_comm, Complex.mul_I_im]

/-- Gauss series decomposition for `Re ψ(-α / 2 + i ω)` along the vertical line
`Re s = -α / 2`. -/
theorem hasSum_re_digamma_vertical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ω : ℝ) :
    HasSum
      (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) -
        (((m : ℝ) + 1) - α / 2) / ((((m : ℝ) + 1) - α / 2) ^ 2 + ω ^ 2))
      ((Complex.digamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)).re +
        Real.eulerMascheroniConstant - (α / 2) / ((α / 2) ^ 2 + ω ^ 2)) := by
  set s : ℂ := -(α / 2 : ℝ) + (ω : ℂ) * Complex.I
  have hsum_c : HasSum (fun m : ℕ ↦ 1 / ((m : ℂ) + 1) - 1 / ((s + 1) + m))
      (Complex.digamma (s + 1) + Real.eulerMascheroniConstant) := by
    have hs_sum := (Complex.summable_gaussSeries (s + 1)).hasSum
    have hs1 : ∀ m : ℕ, s + 1 ≠ -(m : ℂ) := neg_half_alpha_add_mul_I_add_one_ne_neg_nat hα0 hα1 ω
    rw [Complex.digamma_eq_gaussSeries hs1]; simpa [add_assoc] using hs_sum
  have hsum_re := Complex.reCLM.hasSum hsum_c
  simp only [Complex.reCLM_apply] at hsum_re
  have htarget : (Complex.digamma (s + 1) + Real.eulerMascheroniConstant).re =
      (Complex.digamma s).re + Real.eulerMascheroniConstant -
        (α / 2) / ((α / 2) ^ 2 + ω ^ 2) := by
    rw [Complex.digamma_apply_add_one s (neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 ω),
      Complex.add_re, Complex.add_re, Complex.ofReal_re,
      show (s⁻¹).re = -((α / 2) / ((α / 2) ^ 2 + ω ^ 2)) by
        rw [Complex.inv_re]; simp [s, Complex.normSq_apply]; ring]; ring
  rw [htarget] at hsum_re; refine hsum_re.congr_fun fun m ↦ ?_
  simp only [Complex.sub_re, one_div]
  have h1 : (((m : ℂ) + 1)⁻¹).re = ((m : ℝ) + 1)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hre : (s + 1 + (m : ℂ)).re = (m : ℝ) + 1 - α / 2 := by simp [s]; ring
  have him : (s + 1 + (m : ℂ)).im = ω := by simp [s]
  rw [h1, Complex.inv_re, Complex.normSq_apply, hre, him, ← sq, ← sq]

/-- Series expansion for the vertical derivative `d/dω arg (Γ(-α / 2 + i ω))` in the slit
plane. -/
theorem hasDerivAt_arg_Gamma_vertical_series {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsp : Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ ↦ Complex.arg (Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)))
      (-Real.eulerMascheroniConstant + (α / 2) / ((α / 2) ^ 2 + ω ^ 2) +
        ∑' m : ℕ, (1 / ((m : ℝ) + 1) -
          (((m : ℝ) + 1) - α / 2) / ((((m : ℝ) + 1) - α / 2) ^ 2 + ω ^ 2))) ω := by
  have hsum := (hasSum_re_digamma_vertical hα0 hα1 ω).tsum_eq
  have hder := hasDerivAt_arg_Gamma_vertical hα0 hα1 hsp
  have heq : (Complex.digamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant + (α / 2) / ((α / 2) ^ 2 + ω ^ 2) +
        ∑' m : ℕ, (1 / ((m : ℝ) + 1) -
          (((m : ℝ) + 1) - α / 2) / ((((m : ℝ) + 1) - α / 2) ^ 2 + ω ^ 2)) := by
    linarith
  exact heq ▸ hder

/-- Unwrapped Weierstrass phase series for `arg (Γ(-α / 2 + i ω))`. -/
def msmGammaPhaseSeries (α ω : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant * ω - Complex.arg (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) +
    ∑' m : ℕ, (ω / ((m : ℝ) + 1) -
      Complex.arg ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I))

/-- Definitional formula for `msmGammaPhaseSeries`. -/
theorem msmGammaPhaseSeries_def (α ω : ℝ) :
    msmGammaPhaseSeries α ω =
      -Real.eulerMascheroniConstant * ω - Complex.arg (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) +
        ∑' m : ℕ, (ω / ((m : ℝ) + 1) -
          Complex.arg ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) := by
  rfl

private def msmPhaseTerm (α : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  t / ((m : ℝ) + 1) - Complex.arg ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)

private def msmPhaseTermDeriv (α : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  1 / ((m : ℝ) + 1) -
    ((m : ℝ) + 1 - α / 2) / (((m : ℝ) + 1 - α / 2) ^ 2 + t ^ 2)

private lemma msmPhaseTerm_zero {α : ℝ} (hα1 : α < 1) (m : ℕ) :
    msmPhaseTerm α m 0 = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 - α / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [msmPhaseTerm, zero_div, Complex.ofReal_zero, zero_mul, add_zero, zero_sub, neg_eq_zero]
  exact Complex.arg_ofReal_of_nonneg hm.le

private lemma msmPhaseTerm_neg {α : ℝ} (hα1 : α < 1) (m : ℕ) (t : ℝ) :
    msmPhaseTerm α m (-t) = -msmPhaseTerm α m t := by
  have hre : ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).arg ≠ Real.pi := by
    refine Complex.slitPlane_arg_ne_pi ?_
    rw [Complex.mem_slitPlane_iff]
    left
    have hm : (0 : ℝ) < (m : ℝ) + 1 - α / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa using hm
  have hconj : ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
      conj ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, mul_neg, neg_mul]
  simp only [msmPhaseTerm]
  rw [hconj, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hre]
  ring

private lemma msmPhaseTerm_hasDerivAt {α : ℝ} (hα1 : α < 1) (m : ℕ) (t : ℝ) :
    HasDerivAt (msmPhaseTerm α m) (msmPhaseTermDeriv α m t) t := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 - α / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlin : HasDerivAt (fun x : ℝ ↦ x / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 1)) t := by
    simpa only [one_div, id_eq] using (hasDerivAt_id t).div_const ((m : ℝ) + 1)
  exact hlin.sub (hasDerivAt_arg_add_mul_I (Or.inl hm))

private lemma abs_msmPhaseTermDeriv_le {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R)
    (m : ℕ) {t : ℝ} (ht : |t| ≤ R) :
    |msmPhaseTermDeriv α m t| ≤ (4 * R ^ 2 + 4) / ((m : ℝ) + 1) ^ 2 := by
  set a : ℝ := (m : ℝ) + 1 - α / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
  have ha_ge : ((m : ℝ) + 1) / 2 ≤ a := by dsimp [a]; linarith
  have hden_pos : 0 < ((m : ℝ) + 1) * (a ^ 2 + t ^ 2) := by positivity
  have hdiff : msmPhaseTermDeriv α m t =
      (t ^ 2 - (α / 2) * a) / (((m : ℝ) + 1) * (a ^ 2 + t ^ 2)) := by
    dsimp [msmPhaseTermDeriv]
    rw [show (m : ℝ) + 1 - α / 2 = a from rfl]
    field_simp [hm1_ne, (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
    dsimp [a]
    ring
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hnum : |t ^ 2 - (α / 2) * a| ≤ R ^ 2 + ((m : ℝ) + 1) := by
    have htsq : t ^ 2 ≤ R ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have ha_le : a ≤ (m : ℝ) + 1 := by dsimp [a]; linarith
    have halp : (α / 2) * a ≤ (m : ℝ) + 1 := by nlinarith
    have htr := abs_sub (t ^ 2) ((α / 2) * a)
    rw [abs_of_nonneg (sq_nonneg t), abs_of_nonneg (mul_nonneg (by positivity) ha_pos.le)] at htr
    linarith
  have hden_ge : ((m : ℝ) + 1) ^ 3 / 4 ≤ ((m : ℝ) + 1) * (a ^ 2 + t ^ 2) := by
    have ha2 : ((m : ℝ) + 1) ^ 2 / 4 ≤ a ^ 2 := by nlinarith
    have hsum : ((m : ℝ) + 1) ^ 2 / 4 ≤ a ^ 2 + t ^ 2 := by linarith [sq_nonneg t]
    nlinarith
  have h1 : |t ^ 2 - (α / 2) * a| / (((m : ℝ) + 1) * (a ^ 2 + t ^ 2)) ≤
      (R ^ 2 + ((m : ℝ) + 1)) / (((m : ℝ) + 1) ^ 3 / 4) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden_ge
  have h2 : (R ^ 2 + ((m : ℝ) + 1)) / (((m : ℝ) + 1) ^ 3 / 4) =
      4 * R ^ 2 / ((m : ℝ) + 1) ^ 3 + 4 / ((m : ℝ) + 1) ^ 2 := by
    field_simp [hm1_ne]
  have h3 : 4 * R ^ 2 / ((m : ℝ) + 1) ^ 3 + 4 / ((m : ℝ) + 1) ^ 2 ≤
      4 * R ^ 2 / ((m : ℝ) + 1) ^ 2 + 4 / ((m : ℝ) + 1) ^ 2 := by
    have hpow : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := by
      nlinarith [sq_nonneg ((m : ℝ) + 1)]
    gcongr
  have h4 : 4 * R ^ 2 / ((m : ℝ) + 1) ^ 2 + 4 / ((m : ℝ) + 1) ^ 2 =
      (4 * R ^ 2 + 4) / ((m : ℝ) + 1) ^ 2 := by ring
  linarith

private lemma summable_const_div_nat_add_one_sq (C : ℝ) :
    Summable fun m : ℕ ↦ C / ((m : ℝ) + 1) ^ 2 := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).mpr h1
  simpa only [Nat.cast_add, Nat.cast_one, one_div, mul_one, ← div_eq_mul_inv] using
    hshift.mul_left C

private lemma abs_msmPhaseTerm_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (t : ℝ) :
    |msmPhaseTerm α m t| ≤ (4 * t ^ 2 + 4) * |t| / ((m : ℝ) + 1) ^ 2 := by
  set R : ℝ := |t|
  have hR : 0 ≤ R := abs_nonneg t
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := msmPhaseTerm α m) (f' := msmPhaseTermDeriv α m)
    (C := (4 * R ^ 2 + 4) / ((m : ℝ) + 1) ^ 2)
    (fun x _ ↦ (msmPhaseTerm_hasDerivAt hα1 m x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_msmPhaseTermDeriv_le hα0 hα1 hR m (abs_le.mpr ⟨hx.1, hx.2⟩))
    (convex_Icc (-R) R) ⟨by linarith, hR⟩ ⟨neg_abs_le t, le_abs_self t⟩
  rw [msmPhaseTerm_zero hα1 m, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  simpa only [R, sq_abs, mul_div_assoc', div_mul_eq_mul_div] using hmv

/-- Convergence of the Weierstrass phase series terms for `0 < α < 1` and every `ω : ℝ`. -/
theorem summable_msmGammaPhaseSeries_term {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ω : ℝ) :
    Summable fun m : ℕ ↦
      ω / ((m : ℝ) + 1) -
        Complex.arg ((((m : ℝ) + 1 - α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
  refine .of_norm_bounded (summable_const_div_nat_add_one_sq ((4 * ω ^ 2 + 4) * |ω|)) fun m ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_msmPhaseTerm_le hα0 hα1 m ω

/-- Derivative of `msmGammaPhaseSeries α` on `ω ≠ 0` equals `Re ψ(-α / 2 + i ω)`. -/
theorem hasDerivAt_msmGammaPhaseSeries {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hω : ω ≠ 0) :
    HasDerivAt (msmGammaPhaseSeries α)
      ((Complex.digamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)).re) ω := by
  set R : ℝ := |ω| + 1
  have hR : 0 < R := by positivity
  have htsum : HasDerivAt (fun t : ℝ ↦ ∑' m : ℕ, msmPhaseTerm α m t)
      (∑' m : ℕ, msmPhaseTermDeriv α m ω) ω := by
    refine hasDerivAt_tsum_of_isPreconnected
      (summable_const_div_nat_add_one_sq (4 * R ^ 2 + 4))
      Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      (fun m y _ ↦ msmPhaseTerm_hasDerivAt hα1 m y)
      (fun m y hy ↦ ?_) (Metric.mem_ball_self hR)
      (summable_msmGammaPhaseSeries_term hα0 hα1 0) ?_
    · rw [Real.norm_eq_abs]
      have hyR : |y| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
      exact abs_msmPhaseTermDeriv_le hα0 hα1 hR.le m hyR
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ -Real.eulerMascheroniConstant * t)
      (-Real.eulerMascheroniConstant) ω := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id ω).const_mul (-Real.eulerMascheroniConstant)
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.arg (-(α / 2 : ℝ) + (t : ℂ) * Complex.I))
      ((-(α / 2 : ℝ)) / ((-(α / 2 : ℝ)) ^ 2 + ω ^ 2)) ω := by
    simpa only [Complex.ofReal_neg] using hasDerivAt_arg_add_mul_I (a := -(α / 2)) (Or.inr hω)
  have hcomb := (hlin.sub harg).add htsum
  have hsum := (hasSum_re_digamma_vertical hα0 hα1 ω).tsum_eq
  have hderiv_eq : -Real.eulerMascheroniConstant - (-(α / 2 : ℝ)) / ((-(α / 2 : ℝ)) ^ 2 + ω ^ 2) +
      ∑' m : ℕ, msmPhaseTermDeriv α m ω =
      (Complex.digamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)).re := by
    have h1 : (-(α / 2 : ℝ)) / ((-(α / 2 : ℝ)) ^ 2 + ω ^ 2) = -((α / 2) / ((α / 2) ^ 2 + ω ^ 2)) :=
      by ring
    have h2 : (∑' m : ℕ, msmPhaseTermDeriv α m ω) =
        ∑' m : ℕ, (1 / ((m : ℝ) + 1) -
          (((m : ℝ) + 1) - α / 2) / ((((m : ℝ) + 1) - α / 2) ^ 2 + ω ^ 2)) := by
      congr 1 with m
    linarith
  rw [hderiv_eq] at hcomb
  exact hcomb

private lemma Gamma_neg_half_neg_local {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (-(α / 2)) < 0 := by
  have h1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hrec : Real.Gamma (1 - α / 2) = -(α / 2) * Real.Gamma (-(α / 2)) := by
    rw [show 1 - α / 2 = -(α / 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  nlinarith

private lemma msmGammaPhaseSeries_neg {α : ℝ} (hα1 : α < 1) (ω : ℝ) (hω : ω ≠ 0) :
    msmGammaPhaseSeries α (-ω) = -msmGammaPhaseSeries α ω := by
  have harg0 : (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I).arg ≠ Real.pi := by
    refine Complex.slitPlane_arg_ne_pi ?_
    rw [Complex.mem_slitPlane_iff]
    right; simpa using hω
  have hconj0 : (-(α / 2 : ℝ) + ((-ω : ℝ) : ℂ) * Complex.I) =
      conj (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) := by
    rw [map_add, map_neg, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, mul_neg, neg_mul]
  have htsum : (∑' m : ℕ, msmPhaseTerm α m (-ω)) = -(∑' m : ℕ, msmPhaseTerm α m ω) := by
    rw [← tsum_neg]
    congr 1 with m
    exact msmPhaseTerm_neg hα1 m ω
  rw [msmGammaPhaseSeries_def, msmGammaPhaseSeries_def]
  change -Real.eulerMascheroniConstant * (-ω) -
      Complex.arg (-(α / 2 : ℝ) + ((-ω : ℝ) : ℂ) * Complex.I) +
      (∑' m : ℕ, msmPhaseTerm α m (-ω)) =
    -(-Real.eulerMascheroniConstant * ω -
      Complex.arg (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) +
      (∑' m : ℕ, msmPhaseTerm α m ω))
  rw [hconj0, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h harg0, htsum]
  ring

private lemma tendsto_msmGammaPhaseSeries_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (msmGammaPhaseSeries α) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
  have hlin : Tendsto (fun t : ℝ ↦ -Real.eulerMascheroniConstant * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ -Real.eulerMascheroniConstant * t) (𝓝 0)
        (𝓝 (-Real.eulerMascheroniConstant * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun t : ℝ ↦ Complex.arg (-(α / 2 : ℝ) + (t : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 Real.pi) := by
    have hdiv : Tendsto (fun t : ℝ ↦ -(α / 2) * t⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
    have harctan : Tendsto (fun t : ℝ ↦ Real.pi / 2 - Real.arctan (-(α / 2) / t)) (𝓝[>] 0)
        (𝓝 (Real.pi / 2 - (-(Real.pi / 2)))) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Tendsto (fun t : ℝ ↦ Real.arctan (-(α / 2) * t⁻¹)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
      simpa only [div_eq_mul_inv] using h1
    rw [show Real.pi / 2 - (-(Real.pi / 2)) = Real.pi by ring] at harctan
    refine harctan.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have hpos := (Complex.arg_add_mul_I_of_pos (a := -(α / 2)) ht).symm
    simpa only [Complex.ofReal_neg] using hpos
  have hsum_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |∑' m : ℕ, msmPhaseTerm α m t| ≤ (∑' m : ℕ, 8 / ((m : ℝ) + 1) ^ 2) * t := by
    intro t ht
    have hterm : ∀ m : ℕ, ‖msmPhaseTerm α m t‖ ≤ (8 / ((m : ℝ) + 1) ^ 2) * t := by
      intro m
      rw [Real.norm_eq_abs]
      have h1 := abs_msmPhaseTerm_le hα0 hα1 m t
      rw [abs_of_pos ht.1] at h1
      have h2 : 4 * t ^ 2 + 4 ≤ 8 := by nlinarith [ht.1, ht.2]
      calc |msmPhaseTerm α m t|
          ≤ (4 * t ^ 2 + 4) * t / ((m : ℝ) + 1) ^ 2 := h1
        _ ≤ 8 * t / ((m : ℝ) + 1) ^ 2 := by
            have ht0 : 0 ≤ t := ht.1.le
            gcongr
        _ = 8 / ((m : ℝ) + 1) ^ 2 * t := by ring
    have hnorm := norm_tsum_le_tsum_norm (summable_msmGammaPhaseSeries_term hα0 hα1 t).norm
    rw [Real.norm_eq_abs] at hnorm
    have hs8 : Summable fun m : ℕ ↦ 8 / ((m : ℝ) + 1) ^ 2 := summable_const_div_nat_add_one_sq 8
    calc |∑' m : ℕ, msmPhaseTerm α m t|
        ≤ ∑' m : ℕ, ‖msmPhaseTerm α m t‖ := hnorm
      _ ≤ ∑' m : ℕ, (8 / ((m : ℝ) + 1) ^ 2) * t :=
          (summable_msmGammaPhaseSeries_term hα0 hα1 t).norm.tsum_le_tsum hterm (hs8.mul_right t)
      _ = (∑' m : ℕ, 8 / ((m : ℝ) + 1) ^ 2) * t := tsum_mul_right
  have htsum : Tendsto (fun t : ℝ ↦ ∑' m : ℕ, msmPhaseTerm α m t) (𝓝[>] 0) (𝓝 0) := by
    set C : ℝ := ∑' m : ℕ, 8 / ((m : ℝ) + 1) ^ 2
    have h0 : Tendsto (fun t : ℝ ↦ -(C * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ -(C * t)) (𝓝 0) (𝓝 (-(C * 0))) :=
        (tendsto_const_nhds.mul tendsto_id).neg
      rw [mul_zero, neg_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ C * t) (𝓝 0) (𝓝 (C * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one)] with t ht
      linarith [(abs_le.mp (hsum_bound t ht)).1]
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one)] with t ht
      linarith [(abs_le.mp (hsum_bound t ht)).2]
  have htot := (hlin.sub harg).add htsum
  rw [zero_sub, add_zero] at htot
  exact htot

/-- Exact polar decomposition of `Γ(-α / 2 + i ω)` for all `ω ≠ 0` using the unwrapped
Weierstrass phase series `msmGammaPhaseSeries`. -/
theorem Gamma_msm_eq_norm_mul_exp_msmGammaPhaseSeries {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hω : ω ≠ 0) :
    Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) =
      (‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ : ℂ) *
        Complex.exp (Complex.I * (msmGammaPhaseSeries α ω : ℂ)) := by
  let γ : ℝ → ℂ := fun t ↦ Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)
  let H : ℝ → ℂ := fun t ↦
    γ t * ((‖γ t‖ : ℂ))⁻¹ * Complex.exp (-Complex.I * (msmGammaPhaseSeries α t : ℂ))
  have hpos_case : ∀ u : ℝ, 0 < u →
      γ u = (‖γ u‖ : ℂ) * Complex.exp (Complex.I * (msmGammaPhaseSeries α u : ℂ)) := by
    intro u hu
    have hconst_pos : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H 0 t := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hγne : γ t ≠ 0 := by
        dsimp [γ]
        rw [← Complex.ofReal_neg]
        exact Complex.Gamma_add_mul_I_ne_zero ht0
      have hnorm_ne : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hγne
      have hdiff_G := (Complex.differentiableAt_Gamma _
        (neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 t)).hasDerivAt
      have hline : HasDerivAt (fun x : ℝ ↦ (-(α / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)
          Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (-(α / 2 : ℝ) : ℂ)
      have hγ' : HasDerivAt γ (Complex.I * Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I) *
          γ t) t := by
        have hcomp : HasDerivAt (fun x : ℝ ↦ Complex.Gamma (-(α / 2 : ℝ) + (x : ℂ) * Complex.I))
            (deriv Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I) * Complex.I) t :=
          hdiff_G.comp t hline
        have hdg : deriv Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I) =
            Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I) * γ t := by
          rw [Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hγne]
        dsimp only [γ] at hdg ⊢
        rw [hdg] at hcomp
        convert hcomp using 1; ring
      have hnormsq : HasDerivAt (fun x : ℝ ↦ ‖γ x‖ ^ 2)
          (2 * ‖γ t‖ ^ 2 * (Complex.I * Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).re)
          t := by
        have hsq := hγ'.norm_sq
        convert hsq using 1
        rw [Complex.inner, show Complex.I * Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I) *
            γ t * (starRingEnd ℂ) (γ t) =
            Complex.I * Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I) *
              (γ t * (starRingEnd ℂ) (γ t)) by ring,
          Complex.mul_conj', ← Complex.ofReal_pow, mul_comm _ (((‖γ t‖ ^ 2 : ℝ) : ℂ)),
          Complex.re_ofReal_mul]
        ring
      have hnorm : HasDerivAt (fun x : ℝ ↦ ‖γ x‖)
          (‖γ t‖ * (Complex.I * Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).re) t := by
        have hsqrt := hnormsq.sqrt (pow_ne_zero 2 hnorm_ne)
        have heq_norm : (fun x : ℝ ↦ Real.sqrt (‖γ x‖ ^ 2)) = fun x : ℝ ↦ ‖γ x‖ := by
          ext x; exact Real.sqrt_sq (norm_nonneg _)
        rw [heq_norm, Real.sqrt_sq (norm_nonneg _)] at hsqrt
        convert hsqrt using 1
        field_simp [hnorm_ne]
      have hinv_norm : HasDerivAt (fun x : ℝ ↦ ((‖γ x‖ : ℂ))⁻¹)
          (-((‖γ t‖ * (Complex.I * Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).re :
            ℝ) : ℂ) / ((‖γ t‖ : ℂ) ^ 2)) t := by
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hnorm).inv
          (Complex.ofReal_ne_zero.mpr hnorm_ne)
      have hψ := hasDerivAt_msmGammaPhaseSeries hα0 hα1 ht0
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (msmGammaPhaseSeries α x : ℂ)))
          ((-Complex.I * ((Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).re : ℂ)) *
            Complex.exp (-Complex.I * (msmGammaPhaseSeries α t : ℂ))) t := by
        have harg_c : HasDerivAt (fun x : ℝ ↦ -Complex.I * (msmGammaPhaseSeries α x : ℂ))
            (-Complex.I * ((Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).re : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hψ).const_mul (-Complex.I)
        rw [mul_comm (-Complex.I * _)]
        exact harg_c.cexp
      have hprod := (hγ'.mul hinv_norm).mul hexp
      convert hprod using 1
      set ψ := Complex.digamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)
      have hre_split : (ψ.re : ℂ) + Complex.I * (ψ.im : ℂ) = ψ := by
        rw [mul_comm Complex.I, Complex.re_add_im]
      have hIψ : (Complex.I * ψ).re = -ψ.im := by simp
      rw [hIψ]
      have hnorm_c : (‖γ t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
      change 0 = (Complex.I * ψ * γ t * (‖γ t‖ : ℂ)⁻¹ +
          γ t * (-((‖γ t‖ * -ψ.im : ℝ) : ℂ) / (‖γ t‖ : ℂ) ^ 2)) *
          Complex.exp (-Complex.I * (msmGammaPhaseSeries α t : ℂ)) +
        γ t * (‖γ t‖ : ℂ)⁻¹ * (-Complex.I * (ψ.re : ℂ) *
          Complex.exp (-Complex.I * (msmGammaPhaseSeries α t : ℂ)))
      field_simp [hnorm_c]
      push_cast
      rw [show (ψ.re : ℂ) = ψ - Complex.I * (ψ.im : ℂ) by linear_combination hre_split]
      ring_nf
      simp [Complex.I_sq]
    have hdiff_on : DifferentiableOn ℝ H (Set.Ioi 0) :=
      fun t ht ↦ (hconst_pos t ht).differentiableAt.differentiableWithinAt
    have hderiv_zero : ∀ t ∈ Set.Ioi (0 : ℝ), fderivWithin ℝ H (Set.Ioi 0) t = 0 := fun t ht ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioi ht, (hconst_pos t ht).hasFDerivAt.fderiv]
      simp
    have hconst : ∀ t ∈ Set.Ioi (0 : ℝ), H t = H u :=
      fun t ht ↦ (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff_on hderiv_zero ht hu
    have hlim_γ : Tendsto γ (𝓝[>] 0) (𝓝 (Real.Gamma (-(α / 2)) : ℂ)) := by
      have hcont : ContinuousAt γ 0 :=
        ContinuousAt.comp (f := fun x : ℝ ↦ (-(α / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)
          (Complex.continuousAt_Gamma _ (neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 0))
          (Continuous.continuousAt (by fun_prop))
      have hγ0 : γ 0 = (Real.Gamma (-(α / 2)) : ℂ) := by
        simp only [γ, Complex.ofReal_zero, zero_mul, add_zero]
        rw [← Complex.ofReal_neg, Complex.Gamma_ofReal]
      rw [← hγ0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hΓ0_neg : Real.Gamma (-(α / 2)) < 0 := Gamma_neg_half_neg_local hα0 hα1
    have hlim_inv : Tendsto (fun t : ℝ ↦ ((‖γ t‖ : ℂ))⁻¹) (𝓝[>] 0)
        (𝓝 ((-Real.Gamma (-(α / 2)) : ℂ))⁻¹) := by
      have hnorm_lim : Tendsto (fun t : ℝ ↦ (‖γ t‖ : ℂ)) (𝓝[>] 0)
          (𝓝 (‖(Real.Gamma (-(α / 2)) : ℂ)‖ : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_γ.norm)
      have hnorm0 : ‖(Real.Gamma (-(α / 2)) : ℂ)‖ = -Real.Gamma (-(α / 2)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hΓ0_neg]
      rw [hnorm0, Complex.ofReal_neg] at hnorm_lim
      exact hnorm_lim.inv₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hΓ0_neg.ne))
    have hlim_exp : Tendsto (fun t : ℝ ↦ Complex.exp (-Complex.I * (msmGammaPhaseSeries α t : ℂ)))
        (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
      have h1 : Tendsto (fun t : ℝ ↦ -Complex.I * (msmGammaPhaseSeries α t : ℂ)) (𝓝[>] 0)
          (𝓝 (Real.pi * Complex.I)) := by
        have harg := (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_msmGammaPhaseSeries_nhdsGT_zero hα0 hα1)).const_mul (-Complex.I)
        refine harg.congr' ?_ |>.trans_eq ?_
        · exact Eventually.of_forall fun t ↦ by rfl
        · push_cast; ring_nf
      rw [← Complex.exp_pi_mul_I]
      exact h1.cexp
    have hlim_H : Tendsto H (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      have hprod := (hlim_γ.mul hlim_inv).mul hlim_exp
      convert hprod using 2
      have hne : (Real.Gamma (-(α / 2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ0_neg.ne
      field_simp [hne]
    have hHu : H u = 1 := by
      have hconst_lim : Tendsto H (𝓝[>] 0) (𝓝 (H u)) :=
        tendsto_const_nhds.congr'
          (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hconst t ht).symm)
      exact tendsto_nhds_unique hconst_lim hlim_H
    have hnorm_ne : (‖γ u‖ : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
      dsimp [γ]; rw [← Complex.ofReal_neg]
      exact Complex.Gamma_add_mul_I_ne_zero hu.ne'
    have hmul := congrArg (fun z : ℂ ↦
      z * (‖γ u‖ : ℂ) * Complex.exp (Complex.I * (msmGammaPhaseSeries α u : ℂ))) hHu
    dsimp [H] at hmul
    calc γ u = (γ u * (‖γ u‖ : ℂ)⁻¹ * Complex.exp (-Complex.I * (msmGammaPhaseSeries α u : ℂ))) *
          (‖γ u‖ : ℂ) * Complex.exp (Complex.I * (msmGammaPhaseSeries α u : ℂ)) := by
          rw [mul_assoc (γ u * (‖γ u‖ : ℂ)⁻¹), mul_comm (Complex.exp _) (‖γ u‖ : ℂ),
            ← mul_assoc (γ u * (‖γ u‖ : ℂ)⁻¹), mul_assoc (γ u) (‖γ u‖ : ℂ)⁻¹ (‖γ u‖ : ℂ),
            inv_mul_cancel₀ hnorm_ne, mul_one, mul_assoc, ← Complex.exp_add,
            show -Complex.I * (msmGammaPhaseSeries α u : ℂ) +
              Complex.I * (msmGammaPhaseSeries α u : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = (‖γ u‖ : ℂ) * Complex.exp (Complex.I * (msmGammaPhaseSeries α u : ℂ)) := by
          rw [hmul, one_mul]
  rcases lt_or_gt_of_ne hω with hω_neg | hω_pos
  · have hu : 0 < -ω := neg_pos.mpr hω_neg
    have hpos := hpos_case (-ω) hu
    have hconj_s : (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) =
        conj (-(α / 2 : ℝ) + ((-ω : ℝ) : ℂ) * Complex.I) := by
      rw [map_add, map_neg, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
    have hnorm_conj_eq : ‖Complex.Gamma (-(α / 2 : ℝ) + ((-ω : ℝ) : ℂ) * Complex.I)‖ =
        ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ := by
      rw [hconj_s, Complex.Gamma_conj, Complex.norm_conj]
    dsimp [γ] at hpos ⊢
    conv_lhs => rw [hconj_s, Complex.Gamma_conj, hpos]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, msmGammaPhaseSeries_neg hα1 ω hω, hnorm_conj_eq]
    congr 2; push_cast; ring
  · exact hpos_case ω hω_pos

/-- Principal argument agreement `arg (Γ(-α / 2 + i ω)) = msmGammaPhaseSeries α ω` whenever
the unwrapped series value lies in `(-π, π]`. -/
theorem arg_Gamma_msm_eq_msmGammaPhaseSeries {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hω : ω ≠ 0) (hmem : msmGammaPhaseSeries α ω ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)) =
      msmGammaPhaseSeries α ω := by
  have hnorm_pos : 0 < ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ := by
    rw [norm_pos_iff, ← Complex.ofReal_neg]
    exact Complex.Gamma_add_mul_I_ne_zero hω
  rw [Gamma_msm_eq_norm_mul_exp_msmGammaPhaseSeries hα0 hα1 hω,
    mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
    Complex.arg_mul_cos_add_sin_mul_I hnorm_pos hmem

private lemma neg_half_alpha_re_digamma_pos_local {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (Complex.digamma (-(α / 2 : ℝ) : ℂ)).re := by
  have hpoles_h : ∀ m : ℕ, (-(1 / 2 : ℝ) : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hre : -(1 / 2 : ℝ) = -(m : ℝ) := by
      simpa only [Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] using
        congrArg Complex.re h
    rcases m with _ | m
    · norm_num at hre
    · have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have h_half_pos : 0 < (Complex.digamma (-(1 / 2 : ℝ) : ℂ)).re := by
    have hrec := Complex.digamma_apply_add_one (-(1 / 2 : ℝ) : ℂ) hpoles_h
    rw [show (-(1 / 2 : ℝ) : ℂ) + 1 = (1 / 2 : ℂ) by norm_num, Complex.digamma_one_half] at hrec
    have hsub := congrArg Complex.re hrec
    rw [show Complex.log 2 = (Real.log 2 : ℂ) by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)],
      Complex.sub_re, Complex.add_re, show ((-(1 / 2 : ℝ) : ℂ)⁻¹).re = (-2 : ℝ) by norm_num,
      show (-2 * (Real.log 2 : ℂ)).re = -2 * Real.log 2 by
        rw [show (-2 : ℂ) * (Real.log 2 : ℂ) = ((-2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re], Complex.ofReal_re] at hsub
    have hseq16 : Real.eulerMascheroniSeq' 16 = (harmonic 16 : ℝ) - 4 * Real.log 2 := by
      rw [Real.eulerMascheroniSeq']; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
    have hharm16_q : (harmonic 16 : ℚ) < 3381 / 1000 := by
      simp [harmonic, Finset.sum_range_succ]; norm_num
    have hharm16 : ((harmonic 16 : ℚ) : ℝ) < ((3381 / 1000 : ℚ) : ℝ) := Rat.cast_lt.mpr hharm16_q
    have h3381 : ((3381 / 1000 : ℚ) : ℝ) = 3381 / 1000 := by norm_num
    linarith [Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16, Real.log_two_gt_d9]
  have hre_gauss (x : ℝ) (hx : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ)) :
      Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) - 1 / (x + m)) ∧
      (Complex.digamma (x : ℂ)).re =
        -Real.eulerMascheroniConstant + ∑' m : ℕ, (1 / ((m : ℝ) + 1) - 1 / (x + m)) := by
    have hterm : ∀ m : ℕ, 1 / ((m : ℝ) + 1) - 1 / (x + m) =
        Complex.reCLM (1 / ((m : ℂ) + 1) - 1 / ((x : ℂ) + m)) := fun m ↦ by
      rw [show (1 / ((m : ℂ) + 1) - 1 / ((x : ℂ) + m)) =
        ((1 / ((m : ℝ) + 1) - 1 / (x + m) : ℝ) : ℂ) by push_cast; rfl,
        Complex.reCLM_apply, Complex.ofReal_re]
    have hsum_re := (Complex.reCLM.hasSum (Complex.summable_gaussSeries (x : ℂ)).hasSum).congr_fun
      hterm
    refine ⟨hsum_re.summable, ?_⟩
    rw [Complex.digamma_eq_gaussSeries hx, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      hsum_re.tsum_eq, Complex.reCLM_apply]
  obtain ⟨hsa_re, hre_a⟩ := hre_gauss (-(α / 2))
    (by simpa using neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 0)
  obtain ⟨hsh_re, hre_h⟩ := hre_gauss (-(1 / 2)) (by simpa using hpoles_h)
  have hle : ∀ m : ℕ, 1 / ((m : ℝ) + 1) - 1 / (-(1 / 2 : ℝ) + m) ≤
      1 / ((m : ℝ) + 1) - 1 / (-(α / 2) + m) := by
    rintro (_ | m)
    · simp only [Nat.cast_zero, zero_add, div_one, add_zero]
      have : 2 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
      linarith [show 1 / (-(α / 2)) = -(2 / α) by ring,
        show (1 / (-(1 / 2 : ℝ))) = -2 by norm_num]
    · have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hinv := one_div_lt_one_div_of_lt (by linarith : 0 < -(1 / 2 : ℝ) + (m + 1 : ℕ))
        (by linarith : -(1 / 2 : ℝ) + (m + 1 : ℕ) < -(α / 2) + (m + 1 : ℕ))
      push_cast at hinv ⊢; linarith
  rw [Complex.ofReal_neg] at hre_a hre_h
  linarith [hsh_re.tsum_le_tsum hle hsa_re]

/-- Local principal-branch agreement on a positive interval `(0, δ]`: for every `0 < α < 1`, there
exists `δ > 0` such that `arg (Γ(-α / 2 + i ω)) = msmGammaPhaseSeries α ω` for all
`ω ∈ Set.Ioc 0 δ`. -/
theorem exists_pos_arg_Gamma_msm_eq_msmGammaPhaseSeries {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω ∈ Set.Ioc 0 δ,
      Complex.arg (Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)) =
        msmGammaPhaseSeries α ω := by
  let F : ℝ → ℂ := fun t ↦ Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)
  have hpoles : ∀ m : ℕ, (-(α / 2 : ℝ) : ℂ) ≠ -(m : ℂ) := by
    simpa using neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 0
  have hG0 : HasDerivAt Complex.Gamma (deriv Complex.Gamma (-(α / 2 : ℝ) : ℂ))
      ((-(α / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    simpa using (Complex.differentiableAt_Gamma _ hpoles).hasDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (-(α / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (-(α / 2 : ℝ) : ℂ)
  have hdiff_im : HasDerivAt (fun t : ℝ ↦ (F t).im)
      (deriv Complex.Gamma (-(α / 2 : ℝ) : ℂ)).re 0 := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_I_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hG0.comp 0 hline)
  have hderiv_neg : (deriv Complex.Gamma (-(α / 2 : ℝ) : ℂ)).re < 0 := by
    rw [show deriv Complex.Gamma (-(α / 2 : ℝ) : ℂ) =
        Complex.Gamma (-(α / 2 : ℝ) : ℂ) * Complex.digamma (-(α / 2 : ℝ) : ℂ) by
      rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hpoles)],
      show Complex.Gamma (-(α / 2 : ℝ) : ℂ) = (Real.Gamma (-(α / 2)) : ℂ) by
        rw [← Complex.ofReal_neg, Complex.Gamma_ofReal], Complex.re_ofReal_mul]
    exact mul_neg_of_neg_of_pos (Gamma_neg_half_neg_local hα0 hα1)
      (neg_half_alpha_re_digamma_pos_local hα0 hα1)
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hdiff_im) (gt_mem_nhds hderiv_neg))
  have him_neg : ∀ t ∈ Set.Ioc 0 (r₁ / 2), (F t).im < 0 := fun t ht ↦ by
    have ht_lt : t < r₁ := lt_of_le_of_lt ht.2 (half_lt_self hr₁_pos)
    have hsl : slope (fun r ↦ (F r).im) 0 t < 0 := hr₁_lt
      ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1], ht.1.ne'⟩
    have hF0_im : (F 0).im = 0 := by
      simp only [F, Complex.ofReal_zero, zero_mul, add_zero]
      rw [← Complex.ofReal_neg, Complex.Gamma_ofReal, Complex.ofReal_im]
    rw [slope_def_field, hF0_im, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hsl
    exact hsl
  have hF_cont : ContinuousAt F 0 :=
    ContinuousAt.comp (f := fun x : ℝ ↦ (-(α / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I)
      (Complex.continuousAt_Gamma _ (neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 0))
      (Continuous.continuousAt (by fun_prop))
  have htend_arg : Tendsto (fun t : ℝ ↦ (F t).arg) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have hF0 : F 0 = (Real.Gamma (-(α / 2)) : ℂ) := by
      simp only [F, Complex.ofReal_zero, zero_mul, add_zero]
      rw [← Complex.ofReal_neg, Complex.Gamma_ofReal]
    have hre_neg : (Real.Gamma (-(α / 2)) : ℂ).re < 0 := by
      rw [Complex.ofReal_re]; exact Gamma_neg_half_neg_local hα0 hα1
    have him_zero : (Real.Gamma (-(α / 2)) : ℂ).im = 0 := Complex.ofReal_im _
    refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre_neg him_zero).comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · rw [← hF0]; exact hF_cont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (half_pos hr₁_pos)] with t ht
      exact him_neg t ht
  have hdiff_tend : Tendsto (fun t : ℝ ↦ (F t).arg - msmGammaPhaseSeries α t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using htend_arg.sub (tendsto_msmGammaPhaseSeries_nhdsGT_zero hα0 hα1)
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hdiff_tend (Metric.ball_mem_nhds
    0 Real.pi_pos))
  refine ⟨r₂ / 2, half_pos hr₂_pos, fun ω hω ↦ ?_⟩
  have hω_lt : ω < r₂ := lt_of_le_of_lt hω.2 (half_lt_self hr₂_pos)
  have hdist : |(F ω).arg - msmGammaPhaseSeries α ω| < Real.pi := by
    simpa [Real.dist_eq, sub_zero] using hr₂_ball
      ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hω.1], hω.1⟩
  have hpolar := Gamma_msm_eq_norm_mul_exp_msmGammaPhaseSeries hα0 hα1 hω.1.ne'
  have hFne : F ω ≠ 0 := by
    dsimp [F]; rw [← Complex.ofReal_neg]; exact Complex.Gamma_add_mul_I_ne_zero hω.1.ne'
  have hnorm_ne : (‖F ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFne)
  have hexp_eq : Complex.exp (((F ω).arg : ℂ) * Complex.I) =
      Complex.exp ((msmGammaPhaseSeries α ω : ℂ) * Complex.I) := by
    have h1 := (Complex.norm_mul_exp_arg_mul_I (F ω)).trans hpolar
    dsimp [F] at h1 ⊢
    rw [mul_comm Complex.I _] at h1
    exact mul_left_cancel₀ hnorm_ne h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hk_real : (F ω).arg - msmGammaPhaseSeries α ω = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    have hLHS : (((F ω).arg : ℂ) * Complex.I).im = (F ω).arg := by simp
    have hRHS : ((msmGammaPhaseSeries α ω : ℂ) * Complex.I +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        msmGammaPhaseSeries α ω + (k : ℝ) * (2 * Real.pi) := by
      have hk2 : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_im, hk2, Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re,
        Complex.ofReal_re]
    rw [hLHS, hRHS] at him
    linarith
  have hk_lt : |(k : ℝ)| * (2 * Real.pi) < Real.pi := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk_real]
    exact hdist
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    nlinarith [Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hk_real
  linarith

/-- Zeroth-order stationary frequency `ω_α = √((α / 2) * (1 / γ - α / 2))`, where `γ` is the
Euler–Mascheroni constant. -/
def omegaApprox (α : ℝ) : ℝ := Real.sqrt ((α / 2) * (1 / Real.eulerMascheroniConstant - α / 2))

/-- Definitional formula for `omegaApprox`. -/
theorem omegaApprox_def (α : ℝ) :
    omegaApprox α = Real.sqrt ((α / 2) * (1 / Real.eulerMascheroniConstant - α / 2)) := by
  rfl

private lemma one_div_eulerMascheroniConstant_gt :
    0 < Real.eulerMascheroniConstant ∧ 3 / 2 < 1 / Real.eulerMascheroniConstant := by
  have hgam : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  exact ⟨hgam, (lt_div_iff₀ hgam).mpr (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])⟩

/-- Strict positivity of `omegaApprox α` for `0 < α < 1`. -/
theorem omegaApprox_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < omegaApprox α := by
  rw [omegaApprox_def, Real.sqrt_pos]
  exact mul_pos (by linarith) (by linarith [one_div_eulerMascheroniConstant_gt.2])

/-- `omegaApprox α` solves the zeroth-order stationary equation
`-γ + (α / 2) / ((α / 2)^2 + ω^2) = 0` for `0 < α < 1`. -/
theorem omegaApprox_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -Real.eulerMascheroniConstant + (α / 2) / ((α / 2) ^ 2 + (omegaApprox α) ^ 2) = 0 := by
  obtain ⟨hgam, hinv⟩ := one_div_eulerMascheroniConstant_gt
  rw [omegaApprox_def, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)),
    show (α / 2) ^ 2 + (α / 2) * (1 / Real.eulerMascheroniConstant - α / 2) =
      (α / 2) / Real.eulerMascheroniConstant by field_simp [hgam.ne']; ring,
    div_div_cancel₀ (by linarith : α / 2 ≠ 0)]; ring

/-- Uniqueness of `omegaApprox α` as the nonnegative root of
`-γ + (α / 2) / ((α / 2)^2 + ω^2) = 0`. -/
theorem eq_omegaApprox_of_nonneg {α ω : ℝ} (hω : 0 ≤ ω)
    (hstat : -Real.eulerMascheroniConstant + (α / 2) / ((α / 2) ^ 2 + ω ^ 2) = 0) :
    ω = omegaApprox α := by
  have hgam := one_div_eulerMascheroniConstant_gt.1
  have hdiv : (α / 2) / ((α / 2) ^ 2 + ω ^ 2) = Real.eulerMascheroniConstant := by linarith
  have hden_ne : (α / 2) ^ 2 + ω ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hdiv; linarith
  have hmul := ((div_eq_iff hden_ne).mp hdiv).symm
  have h1 : (α / 2) ^ 2 + ω ^ 2 = (α / 2) / Real.eulerMascheroniConstant := by
    field_simp [hgam.ne']; linarith
  rw [omegaApprox_def, ← show ω ^ 2 = (α / 2) * (1 / Real.eulerMascheroniConstant - α / 2) by
    linarith [show (α / 2) / Real.eulerMascheroniConstant - (α / 2) ^ 2 =
      (α / 2) * (1 / Real.eulerMascheroniConstant - α / 2) by ring], Real.sqrt_sq hω]

/-- Linear plateau frequency approximation `ω_k ≈ α * (k * π + φ) / log n`. -/
def approxFreq (α : ℝ) (n k : ℕ) (φ : ℝ) : ℝ := α * ((k : ℝ) * Real.pi + φ) / Real.log n

/-- Definitional formula for `approxFreq`. -/
theorem approxFreq_def (α : ℝ) (n k : ℕ) (φ : ℝ) :
    approxFreq α n k φ = α * ((k : ℝ) * Real.pi + φ) / Real.log n := by
  rfl

/-- `approxFreq α n k φ` solves `(ω / α) * log n - k * π = φ` when `0 < α` and `2 ≤ n`. -/
theorem approxFreq_spec {α : ℝ} {n : ℕ} (k : ℕ) (φ : ℝ) (hα : 0 < α) (hn : 2 ≤ n) :
    approxFreq α n k φ / α * Real.log n - (k : ℝ) * Real.pi = φ := by
  have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [approxFreq_def]; field_simp [hα.ne', hlog]; ring

/-- Characterization of `approxFreq α n k φ` as the unique solution to
`(ω / α) * log n - k * π = φ` when `0 < α` and `2 ≤ n`. -/
theorem eq_approxFreq_iff {α ω : ℝ} {n k : ℕ} {φ : ℝ} (hα : 0 < α) (hn : 2 ≤ n) :
    ω / α * Real.log n - (k : ℝ) * Real.pi = φ ↔ ω = approxFreq α n k φ := by
  have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [approxFreq_def]
  exact ⟨fun h ↦ by field_simp [hα.ne', hlog] at h ⊢; linarith,
    fun h ↦ by rw [h]; field_simp [hα.ne', hlog]; ring⟩

/-! ### 2. Vertical Stirling Exponential Decay and Logarithmic Outlier Cutoff -/

/-- Vertical-line Stirling asymptotic for `‖Γ(-α / 2 + i ω)‖` as `ω → +∞`. -/
theorem tendsto_norm_Gamma_msm_div (α : ℝ) :
    Tendsto (fun ω : ℝ ↦ ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ /
      (Real.sqrt (2 * Real.pi) * ω ^ (-(α + 1) / 2) * Real.exp (-Real.pi * ω / 2)))
      atTop (𝓝 1) := by
  refine ((Complex.tendsto_norm_Gamma_add_mul_I_div (-(α / 2))).comp
    (tendsto_comap_iff.mpr (tendsto_abs_atTop_atTop.comp tendsto_id))).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
  simp only [Function.comp_apply, id_eq, abs_of_nonneg (by linarith : 0 ≤ ω)]
  rw [show -(α / 2) - 1 / 2 = -(α + 1) / 2 by ring, Complex.ofReal_neg]

/-- Two-sided vertical Stirling comparability bounds on `ω ≥ 1` along `Re s = -α / 2`. -/
theorem exists_norm_Gamma_msm_bounds (α : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ω : ℝ, 1 ≤ ω →
      c₁ * ω ^ (-(α + 1) / 2) * Real.exp (-Real.pi * ω / 2) ≤
        ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ ≤
        c₂ * ω ^ (-(α + 1) / 2) * Real.exp (-Real.pi * ω / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := Complex.exists_vertical_Gamma_bounds (-(α / 2))
  refine ⟨c₁, c₂, hc₁, hc₂, fun ω hω ↦ ?_⟩
  have hω0 : 0 ≤ ω := by linarith
  have h := hb ω (by rwa [abs_of_nonneg hω0])
  rw [abs_of_nonneg hω0, show -(α / 2) - 1 / 2 = -(α + 1) / 2 by ring] at h
  simpa [Complex.ofReal_neg] using h

/-- Explicit `approxFreq`-substituted two-sided vertical Stirling comparability bounds for both
`‖Γ(-α / 2 + i ω_k)‖` and `α * ‖Γ(-α / 2 + i ω_k)‖ * √n` when `1 ≤ approxFreq α n k φ`. -/
theorem exists_norm_Gamma_approxFreq_bounds {α : ℝ} (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n k : ℕ) (φ : ℝ), 1 ≤ approxFreq α n k φ →
      (c₁ * (α * ((k : ℝ) * Real.pi + φ) / Real.log n) ^ (-(α + 1) / 2) *
          Real.exp (-α * Real.pi * ((k : ℝ) * Real.pi + φ) / (2 * Real.log n)) ≤
        ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖ ≤
        c₂ * (α * ((k : ℝ) * Real.pi + φ) / Real.log n) ^ (-(α + 1) / 2) *
          Real.exp (-α * Real.pi * ((k : ℝ) * Real.pi + φ) / (2 * Real.log n))) ∧
      (α * c₁ * Real.sqrt n *
          (α * ((k : ℝ) * Real.pi + φ) / Real.log n) ^ (-(α + 1) / 2) *
          Real.exp (-α * Real.pi * ((k : ℝ) * Real.pi + φ) / (2 * Real.log n)) ≤
        α * ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖ *
          Real.sqrt n ∧
      α * ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖ *
          Real.sqrt n ≤
        α * c₂ * Real.sqrt n *
          (α * ((k : ℝ) * Real.pi + φ) / Real.log n) ^ (-(α + 1) / 2) *
          Real.exp (-α * Real.pi * ((k : ℝ) * Real.pi + φ) / (2 * Real.log n))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := exists_norm_Gamma_msm_bounds α
  refine ⟨c₁, c₂, hc₁, hc₂, fun n k φ hω ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hb (approxFreq α n k φ) hω
  have hexp : -Real.pi * approxFreq α n k φ / 2 =
      -α * Real.pi * ((k : ℝ) * Real.pi + φ) / (2 * Real.log n) := by
    rw [approxFreq_def]; ring
  have hlo' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlo hα.le) (Real.sqrt_nonneg n)
  have hhi' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhi hα.le) (Real.sqrt_nonneg n)
  rw [hexp] at hlo hhi hlo' hhi'
  have hbase : approxFreq α n k φ = α * ((k : ℝ) * Real.pi + φ) / Real.log n :=
    approxFreq_def _ _ _ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [← hbase] using hlo
  · simpa only [← hbase] using hhi
  · convert hlo' using 1; rw [hbase]; ring
  · convert hhi' using 1; rw [hbase]; ring

/-- Explicit `approxFreq`-substituted vertical Stirling asymptotic limit for `‖Γ(-α / 2 + i ω_k)‖`
along any filter where `approxFreq α (n i) (k i) φ → +∞`. -/
theorem tendsto_norm_Gamma_approxFreq_div {ι : Type*} {l : Filter ι} {α φ : ℝ}
    {n k : ι → ℕ} (_hα : 0 < α)
    (htend : Tendsto (fun i ↦ approxFreq α (n i) (k i) φ) l atTop) :
    Tendsto
      (fun i ↦ ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α (n i) (k i) φ : ℂ) * Complex.I)‖ /
        (Real.sqrt (2 * Real.pi) *
          (α * ((k i : ℝ) * Real.pi + φ) / Real.log (n i)) ^ (-(α + 1) / 2) *
          Real.exp (-α * Real.pi * ((k i : ℝ) * Real.pi + φ) / (2 * Real.log (n i)))))
      l (𝓝 1) := by
  refine ((tendsto_norm_Gamma_msm_div α).comp htend).congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [approxFreq_def,
    show -Real.pi * (α * ((k i : ℝ) * Real.pi + φ) / Real.log (n i)) / 2 =
        -α * Real.pi * ((k i : ℝ) * Real.pi + φ) / (2 * Real.log (n i)) by
      simp only [div_eq_mul_inv, mul_inv]; ring]

/-- Explicit `approxFreq`-substituted vertical Stirling asymptotic limit for the eigenvalue
prefactor `α * ‖Γ(-α / 2 + i ω_k)‖ * √n` along any filter with `n i ≥ 2` eventually and
`approxFreq α (n i) (k i) φ → +∞`. -/
theorem tendsto_eigenvalue_prefactor_approxFreq_div {ι : Type*} {l : Filter ι} {α φ : ℝ}
    {n k : ι → ℕ} (hα : 0 < α) (hn : ∀ᶠ i in l, 2 ≤ n i)
    (htend : Tendsto (fun i ↦ approxFreq α (n i) (k i) φ) l atTop) :
    Tendsto
      (fun i ↦
        (α * ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α (n i) (k i) φ : ℂ) * Complex.I)‖ *
            Real.sqrt (n i)) /
          (α * Real.sqrt (2 * Real.pi * (n i : ℝ)) *
            (α * ((k i : ℝ) * Real.pi + φ) / Real.log (n i)) ^ (-(α + 1) / 2) *
            Real.exp (-α * Real.pi * ((k i : ℝ) * Real.pi + φ) / (2 * Real.log (n i)))))
      l (𝓝 1) := by
  refine (tendsto_norm_Gamma_approxFreq_div hα htend).congr' ?_
  filter_upwards [hn] with i hi
  have hni_pos : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
  have hsqrt : Real.sqrt (2 * Real.pi * (n i : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (n i) := Real.sqrt_mul (by positivity) _
  have hsqrt_ne : Real.sqrt (n i) ≠ 0 := (Real.sqrt_pos.mpr hni_pos).ne'
  rw [hsqrt]
  field_simp [hα.ne', hsqrt_ne]

/-- For `0 < α` and any bulk-edge prefactor `C_H > 0`, there exists `W₀ ≥ 1` such that
`α * ‖Γ(-α / 2 + i ω)‖ ≤ C_H` for all `ω ≥ W₀`. -/
theorem exists_cutoff_norm_Gamma_le {α C_H : ℝ} (hα : 0 < α) (hCH : 0 < C_H) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ ω : ℝ, W₀ ≤ ω →
      α * ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ ≤ C_H := by
  obtain ⟨_, c₂, _, hc₂, hbounds⟩ := exists_norm_Gamma_msm_bounds α
  set W₀ : ℝ := max 1 (2 / Real.pi * Real.log (α * c₂ / C_H) + 1)
  refine ⟨W₀, le_max_left _ _, fun ω hω ↦ ?_⟩
  have hω1 : 1 ≤ ω := (le_max_left _ _).trans hω
  have hrpow : ω ^ (-(α + 1) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hω1 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith [(le_max_right (1 : ℝ) _).trans hω] : 2 / Real.pi * Real.log (α * c₂ / C_H) ≤ ω)
    (div_pos Real.pi_pos zero_lt_two).le
  rw [show Real.pi / 2 * (2 / Real.pi * Real.log (α * c₂ / C_H)) =
    Real.log (α * c₂ / C_H) by field_simp [Real.pi_ne_zero]] at hmul
  have hexp_le : Real.exp (-Real.pi * ω / 2) ≤ C_H / (α * c₂) :=
    (Real.exp_le_exp.mpr (by linarith : -Real.pi * ω / 2 ≤ -Real.log (α * c₂ / C_H))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
  have h1 : ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ ≤
      c₂ * Real.exp (-Real.pi * ω / 2) :=
    ((hbounds ω hω1).2.trans (show c₂ * ω ^ (-(α + 1) / 2) * Real.exp (-Real.pi * ω / 2) ≤
      c₂ * 1 * Real.exp (-Real.pi * ω / 2) by gcongr)).trans_eq (by ring)
  calc α * ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖
      ≤ α * (c₂ * (C_H / (α * c₂))) :=
        (mul_le_mul_of_nonneg_left h1 hα.le).trans (by gcongr)
    _ = C_H := by field_simp [hα.ne', hc₂.ne']

/-- Logarithmic outlier index bound: any mode index `k` whose linear frequency
`approxFreq α n k φ` exceeds a bulk-edge prefactor `C_H` valid above `W₀` satisfies
`k < (W₀ / (α * π)) * log n - φ / π`. -/
theorem outlier_index_lt_of_cutoff {α C_H W₀ φ : ℝ} {n k : ℕ} (hα : 0 < α) (hn : 2 ≤ n)
    (hcut : ∀ ω : ℝ, W₀ ≤ ω →
      α * ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ ≤ C_H)
    (hgt : C_H < α * ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖) :
    (k : ℝ) < (W₀ / (α * Real.pi)) * Real.log n - φ / Real.pi := by
  have hω_lt : approxFreq α n k φ < W₀ := by
    by_contra hle; push Not at hle; exact absurd (hcut _ hle) (not_le_of_gt hgt)
  rw [approxFreq_def, div_lt_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))] at hω_lt
  have hmul := mul_lt_mul_of_pos_right hω_lt (inv_pos.mpr (mul_pos hα Real.pi_pos))
  linarith [show α * ((k : ℝ) * Real.pi + φ) * (α * Real.pi)⁻¹ = (k : ℝ) + φ / Real.pi by
      field_simp [hα.ne', Real.pi_ne_zero],
    show W₀ * Real.log (n : ℝ) * (α * Real.pi)⁻¹ =
      (W₀ / (α * Real.pi)) * Real.log (n : ℝ) by ring]

/-! ### 3. Outlier Eigenvector Entries, Hub-Scaled Repairs, and Counterexamples -/

/-- Predicted `j`-th eigenvector entry `v^{(j)} = ν(x_j)` evaluated at the deterministic Pareto
quantile weight `x_j = detParetoWeight α n j`. -/
def msmEigenvecEntry (α ω : ℝ) (n j : ℕ) : ℝ := msmEigenfn α ω (detParetoWeight α n j)

/-- Definitional formula for `msmEigenvecEntry`. -/
theorem msmEigenvecEntry_def (α ω : ℝ) (n j : ℕ) :
    msmEigenvecEntry α ω n j = msmEigenfn α ω (detParetoWeight α n j) := by
  rfl

/-- Exact equivalence of `msmEigenvecEntry` with the `√(n / (j * α^2))` log-periodic form for
`0 < α`, `1 ≤ n`, and `1 ≤ j`. -/
theorem msmEigenvecEntry_eq_eigenvec {α ω : ℝ} {n j : ℕ} (hα : 0 < α) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    msmEigenvecEntry α ω n j = Real.sqrt ((n : ℝ) / ((j : ℝ) * α ^ 2)) *
      ((((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
        Complex.Gamma (1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
        (((n : ℝ) / (j : ℝ) : ℝ) : ℂ) ^ (((ω : ℂ) * Complex.I) / (α : ℂ))).re := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hnj_pos : 0 < (n : ℝ) / (j : ℝ) := div_pos hn_pos hj_pos
  rw [msmEigenvecEntry_def, detParetoWeight_def, msmEigenfn_def,
    show (((n : ℝ) / (j : ℝ)) ^ (1 / α)) ^ (α / 2) / α =
      Real.sqrt ((n : ℝ) / ((j : ℝ) * α ^ 2)) by
    rw [← Real.rpow_mul hnj_pos.le, show (1 / α) * (α / 2) = 1 / 2 by field_simp [hα.ne'],
      ← Real.sqrt_eq_rpow, Real.sqrt_div hn_pos.le, Real.sqrt_div hn_pos.le,
      Real.sqrt_mul hj_pos.le, Real.sqrt_sq hα.le, div_div],
    show ((((n : ℝ) / (j : ℝ)) ^ (1 / α) : ℝ) : ℂ) ^ ((ω : ℂ) * Complex.I) =
      (((n : ℝ) / (j : ℝ) : ℝ) : ℂ) ^ (((ω : ℂ) * Complex.I) / (α : ℂ)) by
    rw [ofReal_rpow_cpow hnj_pos]; congr 1; push_cast; ring]

/-- Exact equivalence of `msmEigenvecEntry` with the `-√(n / j) * (α / 4 + ω^2 / α)` Gamma-shifted
form for `0 < α`, `1 ≤ n`, and `1 ≤ j`. -/
theorem msmEigenvecEntry_eq_Seq_eigenvec {α ω : ℝ} {n j : ℕ} (hα : 0 < α) (hn : 1 ≤ n)
    (hj : 1 ≤ j) :
    msmEigenvecEntry α ω n j =
      -Real.sqrt ((n : ℝ) / (j : ℝ)) * (α / 4 + ω ^ 2 / α) *
        (Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
          (((n : ℝ) / (j : ℝ) : ℝ) : ℂ) ^ (((ω : ℂ) * Complex.I) / (α : ℂ))).re := by
  rw [msmEigenvecEntry_eq_eigenvec hα hn hj]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hrec : Complex.Gamma (1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) =
      (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
        Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) := by
    rw [show 1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I =
      (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) + 1 by ring]
    exact Complex.Gamma_add_one _ (neg_half_alpha_sub_mul_I_ne_zero hα ω)
  have hprod : (((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
      (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) = ((-(α ^ 2 / 4 + ω ^ 2) : ℝ) : ℂ) := by
    push_cast; linear_combination (ω : ℂ) ^ 2 * Complex.I_sq
  have hsqrt : Real.sqrt ((n : ℝ) / ((j : ℝ) * α ^ 2)) = Real.sqrt ((n : ℝ) / (j : ℝ)) / α := by
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_div hn_pos.le, Real.sqrt_mul hj_pos.le,
      Real.sqrt_sq hα.le, div_div]
  rw [hrec, ← mul_assoc _ (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I), hprod, mul_assoc,
    Complex.re_ofReal_mul, hsqrt]
  field_simp [hα.ne']

/-- Repaired eigenvalue-scaled eigenvector entry formula at an admissible frequency:
`v_k^{(j)} = (λ_k / (α * √j)) * (α / 4 + ω_k^2 / α) * cos ((ω_k / α) * log j)`. -/
theorem msmEigenvecEntry_eq_repaired {α ω lam : ℝ} {n k j : ℕ} (hα : 0 < α) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hadm : IsAdmissibleFreq α n k ω) (hlam : lam = (msmSpiralPlus α n ω).re) :
    msmEigenvecEntry α ω n j =
      (lam / (α * Real.sqrt j)) * (α / 4 + ω ^ 2 / α) * Real.cos ((ω / α) * Real.log j) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hspiral_real : msmSpiralPlus α n ω = (lam : ℂ) := by
    rw [hlam, msmSpiralPlus_eq_of_isAdmissibleFreq hadm, Complex.ofReal_re]
  have hcpow_split : (((n : ℝ) / (j : ℝ) : ℝ) : ℂ) ^ (((ω : ℂ) * Complex.I) / (α : ℂ)) =
      Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((ω / α * Real.log j : ℝ) : ℂ) * Complex.I)) := by
    have hnj_pos : 0 < (n : ℝ) / (j : ℝ) := div_pos hn_pos hj_pos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnj_pos.ne'),
      ← Complex.ofReal_log hnj_pos.le, Real.log_div hn_pos.ne' hj_pos.ne', ← Complex.exp_add]
    congr 1; push_cast; field_simp [hα.ne']; ring
  have hGamma_lam : -((Real.sqrt n : ℂ) * Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
      Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) = ((lam / α : ℝ) : ℂ) := by
    rw [show -((Real.sqrt n : ℂ) * Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
        Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) =
          msmSpiralPlus α n ω / (α : ℂ) by
      rw [msmSpiralPlus_def, eq_div_iff (Complex.ofReal_ne_zero.mpr hα.ne')]; ring,
      hspiral_real, Complex.ofReal_div]
  rw [msmEigenvecEntry_eq_Seq_eigenvec hα hn hj, Real.sqrt_div hn_pos.le, hcpow_split]
  set E : ℂ := Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)
  set F : ℂ := Complex.exp (-(((ω / α * Real.log j : ℝ) : ℂ) * Complex.I))
  have hinside : (Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * (E * F)).re *
      (-Real.sqrt n) = (lam / α) * Real.cos ((ω / α) * Real.log j) := by
    rw [mul_comm, ← Complex.re_ofReal_mul, show ((-Real.sqrt n : ℝ) : ℂ) *
        (Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * (E * F)) =
        (-((Real.sqrt n : ℂ) * Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * E)) * F by
          push_cast; ring, hGamma_lam, Complex.re_ofReal_mul]
    dsimp only [F]
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [show -(Real.sqrt n / Real.sqrt j) * (α / 4 + ω ^ 2 / α) *
      (Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * (E * F)).re =
      ((α / 4 + ω ^ 2 / α) / Real.sqrt j) *
        ((Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * (E * F)).re * (-Real.sqrt n)) by
    ring, hinside]; ring

/-- Repaired hub-node (`j = 1`) eigenvector entry
`v_k^{(1)} = (λ_k / α) * (α / 4 + ω_k^2 / α)`. -/
theorem msmEigenvecEntry_one_eq_repaired {α ω lam : ℝ} {n k : ℕ} (hα : 0 < α) (hn : 1 ≤ n)
    (hadm : IsAdmissibleFreq α n k ω) (hlam : lam = (msmSpiralPlus α n ω).re) :
    msmEigenvecEntry α ω n 1 = (lam / α) * (α / 4 + ω ^ 2 / α) := by
  simpa using msmEigenvecEntry_eq_repaired hα hn le_rfl hadm hlam

/-- Log-periodic `j^{-1 / 2}` modulation of general eigenvector entries relative to the hub entry
`j = 1`. -/
theorem msmEigenvecEntry_eq_first_mul_cos {α ω : ℝ} {n k j : ℕ} (hα : 0 < α) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hadm : IsAdmissibleFreq α n k ω) :
    msmEigenvecEntry α ω n j =
      msmEigenvecEntry α ω n 1 * (Real.cos ((ω / α) * Real.log j) / Real.sqrt j) := by
  rw [msmEigenvecEntry_eq_repaired hα hn hj hadm rfl,
    msmEigenvecEntry_one_eq_repaired hα hn hadm rfl]; ring

/-- Counterexample refuting the omission of `1 / α` in the hub eigenvector formula on a
non-degenerate `n = 2` graph: at `α = 1 / 2`, `n = 2`, `k = 1`, `ω = 0`, `j = 1`, the actual entry
is twice the unscaled value. -/
theorem counterexample_eigenvec_missing_inv_alpha :
    IsAdmissibleFreq (1 / 2) 2 1 0 ∧ msmEigenvecEntry (1 / 2) 0 2 1 ≠
      (-1 : ℝ) ^ (1 + 1) * (msmSpiralPlus (1 / 2) 2 0).re * ((1 / 2) / 4 + 0 ^ 2 / (1 / 2)) := by
  have hadm := isAdmissibleFreq_one_zero (α := 1 / 2) (by norm_num) (by norm_num) 2
  refine ⟨hadm, fun heq ↦ ?_⟩
  rw [msmEigenvecEntry_one_eq_repaired (by norm_num : (0 : ℝ) < 1 / 2) (by decide) hadm rfl] at heq
  nlinarith [msmSpiralPlus_zero_re_pos (α := 1 / 2) (n := 2) (by norm_num) (by norm_num)
    (by decide)]

/-- Counterexample refuting the spurious `(-1)^{k + 1}` sign factor in front of `λ_k`: for any
`0 < α < 1` and sufficiently large `n`, at `k = 2` the admissible frequency `ω > 0` yields
`v_2^{(1)} < 0` whereas `(-1)^{2 + 1} * (λ_2 / α) * (α / 4 + ω^2 / α) > 0`. -/
theorem counterexample_eigenvec_spurious_sign {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ω : ℝ, 0 < ω ∧ IsAdmissibleFreq α n 2 ω ∧
      msmEigenvecEntry α ω n 1 ≠
        (-1 : ℝ) ^ (2 + 1) * ((msmSpiralPlus α n ω).re / α) * (α / 4 + ω ^ 2 / α) := by
  obtain ⟨N, hN⟩ := exists_admissibleFreq_of_large hα0 hα1 (k := 2) le_rfl
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  obtain ⟨ω, hω, hadm⟩ := hN n ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  refine ⟨ω, hω, hadm, fun heq ↦ ?_⟩
  have hlam_neg : (msmSpiralPlus α n ω).re < 0 := by
    rw [msmSpiralPlus_eq_of_isAdmissibleFreq hadm, Complex.ofReal_re,
      show ((-1 : ℝ) ^ (2 + 1)) = -1 by norm_num]
    have hnorm : 0 < ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ := by
      rw [← Complex.ofReal_neg]
      exact norm_pos_iff.mpr (Complex.Gamma_add_mul_I_ne_zero (a := -(α / 2)) hω.ne')
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    nlinarith [mul_pos (mul_pos hα0 hnorm) hsqrt]
  rw [msmEigenvecEntry_one_eq_repaired hα0 hn1 hadm rfl,
     show ((-1 : ℝ) ^ (2 + 1) : ℝ) = -1 by norm_num] at heq
  exact (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlam_neg hα0)
    (by positivity : 0 < α / 4 + ω ^ 2 / α)).ne (by linarith)

/-- Counterexample refuting the imaginary unit inside `cos` directly on the second eigenvector
entry `v_2^{(2)}` at a genuine admissible frequency `IsAdmissibleFreq α n 2 ω` for all
sufficiently large `n ≥ 2`. -/
theorem counterexample_eigenvec_spurious_I {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n ∧ ∃ ω : ℝ, 0 < ω ∧ IsAdmissibleFreq α n 2 ω ∧
      (msmEigenvecEntry α ω n 2 : ℂ) ≠
        (msmEigenvecEntry α ω n 1 : ℂ) *
          Complex.cos (Complex.I * (((ω / α) * Real.log 2 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ) := by
  obtain ⟨N, hN⟩ := exists_admissibleFreq_of_large hα0 hα1 (k := 2) le_rfl
  refine ⟨max N 2, fun n hn ↦ ⟨(le_max_right _ _).trans hn, ?_⟩⟩
  obtain ⟨ω, hω, hadm⟩ := hN n ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) ((le_max_right _ _).trans hn)
  refine ⟨ω, hω, hadm, fun heq ↦ ?_⟩
  have hlam_neg : (msmSpiralPlus α n ω).re < 0 := by
    rw [msmSpiralPlus_eq_of_isAdmissibleFreq hadm, Complex.ofReal_re,
      show ((-1 : ℝ) ^ (2 + 1)) = -1 by norm_num]
    have hnorm : 0 < ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ := by
      rw [← Complex.ofReal_neg]
      exact norm_pos_iff.mpr (Complex.Gamma_add_mul_I_ne_zero (a := -(α / 2)) hω.ne')
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    nlinarith [mul_pos (mul_pos hα0 hnorm) hsqrt]
  have hv1_ne : msmEigenvecEntry α ω n 1 ≠ 0 := by
    rw [msmEigenvecEntry_one_eq_repaired hα0 hn1 hadm rfl]
    exact (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlam_neg hα0)
      (by positivity : 0 < α / 4 + ω ^ 2 / α)).ne
  have hcos_I : Complex.cos (Complex.I * (((ω / α) * Real.log 2 : ℝ) : ℂ)) =
      (Real.cosh ((ω / α) * Real.log 2) : ℂ) := by
    rw [mul_comm Complex.I _, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  rw [hcos_I] at heq
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re,
    msmEigenvecEntry_eq_first_mul_cos hα0 hn1 (by decide : 1 ≤ 2) hadm] at hre
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcos_eq_cosh : Real.cos ((ω / α) * Real.log 2) = Real.cosh ((ω / α) * Real.log 2) := by
    have hre' := congrArg (· * Real.sqrt 2) hre
    rw [show (↑(2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hre'
    field_simp [hsqrt2] at hre'
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hre'
  have hθ_pos : 0 < (ω / α) * Real.log 2 :=
    mul_pos (div_pos hω hα0) (Real.log_pos (by norm_num))
  have hcosh_gt_one : 1 < Real.cosh ((ω / α) * Real.log 2) := by
    rw [Real.cosh_eq]
    have h1 := Real.add_one_lt_exp hθ_pos.ne'
    have h2 := Real.add_one_lt_exp (neg_ne_zero.mpr hθ_pos.ne')
    linarith
  linarith [Real.cos_le_one ((ω / α) * Real.log 2)]

/-! ### 4. End-to-End Bulk-Versus-Outlier `√n` Scale Synthesis -/

/-- At any admissible frequency `IsAdmissibleFreq α n k ω` with `0 ≤ α`, `msmSpiralPlus α n ω` is
real and has magnitude `α * ‖Γ(-α / 2 + i ω)‖ * √n`. -/
theorem norm_msmSpiralPlus_of_isAdmissibleFreq {α : ℝ} (hα : 0 ≤ α) {n k : ℕ} {ω : ℝ}
    (hadm : IsAdmissibleFreq α n k ω) :
    (msmSpiralPlus α n ω).im = 0 ∧
      ‖msmSpiralPlus α n ω‖ =
        α * ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ * Real.sqrt n := by
  rw [msmSpiralPlus_eq_of_isAdmissibleFreq hadm]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg hα, abs_norm, abs_of_nonneg (Real.sqrt_nonneg n)]

/-- End-to-end `√n` bulk-versus-outlier scale synthesis in the infinite-mean Pareto regime
`0 < α < 1`:
1. The principal structural eigenvalue scales as `2 Γ(1 - α / 2) √n > 0` for `n ≥ 1`.
2. Every admissible spiral intersection `IsAdmissibleFreq α n k ω` lies on the real axis with
   magnitude `α ‖Γ(-α / 2 + i ω)‖ √n`.
3. Under `msmGraphMeasure` at coupling `msmScale α n`, the expected `ℓ²` operator norm of the
   noise matrix `msmNoiseMatrix` is universally bounded by `3 √n + 64 √(log n)` for `n ≥ 2`.
4. Relative to any bulk-edge prefactor `C_H > 0` on the `√n` scale, every mode index `k` whose
   linear-approximation spiral magnitude exceeds `C_H √n` satisfies an `O(log n)` upper bound
   `k < (W₀ / (α π)) log n - φ / π`. -/
theorem msm_bulk_vs_outlier_scale {α C_H : ℝ} (φ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hCH : 0 < C_H) :
    (∀ n : ℕ, 1 ≤ n →
      principalEigenvalue α n = 2 * Real.Gamma (1 - α / 2) * Real.sqrt n ∧
        0 < principalEigenvalue α n) ∧
    (∀ (n k : ℕ) (ω : ℝ), IsAdmissibleFreq α n k ω →
      (msmSpiralPlus α n ω).im = 0 ∧
        ‖msmSpiralPlus α n ω‖ =
          α * ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ * Real.sqrt n) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i),
      ∫ G, ‖msmNoiseMatrix (msmScale α n) x G‖
          ∂msmGraphMeasure (msmScale α n) (msmScale_nonneg α n) x hx ≤
        3 * Real.sqrt n + 64 * Real.sqrt (Real.log n)) ∧
    (∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ k : ℕ,
      C_H * Real.sqrt n <
        α * ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖ *
          Real.sqrt n →
      (k : ℝ) < (W₀ / (α * Real.pi)) * Real.log n - φ / Real.pi) := by
  refine ⟨fun n hn ↦ ⟨principalEigenvalue_eq hα0 n, principalEigenvalue_pos hα0 hα1 hn⟩,
    fun n k ω hadm ↦ norm_msmSpiralPlus_of_isAdmissibleFreq hα0.le hadm,
    fun {n} hn x hx ↦
      integral_opNorm_msmNoiseMatrix_le_sqrt_n hn (msmScale α n) (msmScale_nonneg α n) x hx,
    ?_⟩
  obtain ⟨W₀, hW₀, hcut⟩ := exists_cutoff_norm_Gamma_le hα0 hCH
  refine ⟨W₀, hW₀, fun {n} hn k hgt ↦ ?_⟩
  have hgt' :
      C_H < α * ‖Complex.Gamma (-(α / 2 : ℝ) + (approxFreq α n k φ : ℂ) * Complex.I)‖ :=
    lt_of_mul_lt_mul_right hgt (Real.sqrt_nonneg n)
  exact outlier_index_lt_of_cutoff hα0 hn hcut hgt'

end Papers.arxiv_2509_12407

end
