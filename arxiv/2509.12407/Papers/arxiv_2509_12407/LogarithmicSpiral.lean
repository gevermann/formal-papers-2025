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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Papers.arxiv_2509_12407.LaplaceOperator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Logarithmic Spirals, Paired-Branch Eigenfunctions, and Admissible Frequencies

This module formalizes the complex scaling exponents, logarithmic spirals (`spira mirabilis`),
conjugate-paired continuum eigenfunctions, quantitative operator remainder bounds, and the
admissible frequency equation for higher eigenvalues (`k ≥ 1`) of the annealed Multi-Scale Model
(MSM) in the infinite-mean Pareto regime `0 < α < 1` (`arXiv:2509.12407`,
`IDRM.tex`, Section "Next eigenvalues" and Supplementary
Information Section "Eigenvalues for `k > 1`", proved under standard Lean axioms):

1. **Complex scaling exponents and logarithmic spirals**:
   `betaPlus`, `betaMinus`, characterization `eq_sub_conj_iff_re_eq_half` of the exponent-matching
   relations `β⁺ = α - β⁺` (`γ = α / 2, ω = 0`) vs `β⁺ = α - β⁻` (`γ = α / 2`), and the upper and
   lower spirals `msmSpiralPlus` and `msmSpiralMinus` with conjugation symmetry, real-axis
   characterization, and agreement `msmSpiralPlus α n 0 = principalEigenvalue α n` at `ω = 0`.
2. **Paired-branch continuum eigenfunctions and quantitative `msmIntegralOp` asymptotics**:
   `msmEigenfn`, representation `msmEigenfn_eq_paired_branch` via `msmTestFn`, exact operator
   action `msmIntegralOp_msmEigenfn` in terms of `paretoLaplaceTransform`, leading-term matching
   `msmEigenfn_leading_asymp_match`, quantitative remainder bounds
   `norm_msmIntegralOp_msmEigenfn_sub_leading_le` and `norm_msmIntegralOp_msmEigenfn_sub_le` of
   order `O(n^{-1 / α})`, and the `√n`-scaled limit
   `tendsto_sqrt_mul_msmIntegralOp_msmEigenfn_sub` showing that the operator remainder is
   `o(n^{-1 / 2})` for `0 < α < 1`.
3. **Half-open principal argument `argNegPi` and admissible frequencies `IsAdmissibleFreq`**:
   polar decomposition on `[-π, π)`, exact `k = 1, ω = 0` principal solution
   `isAdmissibleFreq_one_zero`, non-existence of `k = 0` solutions on `ω ≥ 0` for large `n`
   (`not_isAdmissibleFreq_zero_of_im_neg_on`, `eventually_not_isAdmissibleFreq_zero`), the
   repaired `(-1)^{k + 1}` eigenvalue formula `msmSpiralPlus_eq_of_isAdmissibleFreq`, an explicit
   counterexample `counterexample_eigenvk_sign` refuting `(-1)^k`, and intermediate-value
   existence of `ω_k > 0` for every `k ≥ 2` and sufficiently large `n`
   (`exists_admissibleFreq_of_im_neg_on`, `exists_admissibleFreq_of_large`).

## Main declarations

- `Papers.arxiv_2509_12407.betaPlus`, `Papers.arxiv_2509_12407.betaMinus`,
  `Papers.arxiv_2509_12407.eq_sub_conj_iff_re_eq_half`.
- `Papers.arxiv_2509_12407.msmSpiralPlus`, `Papers.arxiv_2509_12407.msmSpiralMinus`,
  `Papers.arxiv_2509_12407.msmSpiralMinus_eq_conj_msmSpiralPlus`,
  `Papers.arxiv_2509_12407.msmSpiralPlus_zero_eq_principalEigenvalue`.
- `Papers.arxiv_2509_12407.msmEigenfn`,
  `Papers.arxiv_2509_12407.msmEigenfn_eq_paired_branch`,
  `Papers.arxiv_2509_12407.msmIntegralOp_msmEigenfn`,
  `Papers.arxiv_2509_12407.msmEigenfn_leading_asymp_match`,
  `Papers.arxiv_2509_12407.norm_msmIntegralOp_msmEigenfn_sub_le`,
  `Papers.arxiv_2509_12407.tendsto_sqrt_mul_msmIntegralOp_msmEigenfn_sub`.
- `Papers.arxiv_2509_12407.argNegPi`, `Papers.arxiv_2509_12407.IsAdmissibleFreq`,
  `Papers.arxiv_2509_12407.isAdmissibleFreq_one_zero`,
  `Papers.arxiv_2509_12407.not_isAdmissibleFreq_zero_of_im_neg_on`,
  `Papers.arxiv_2509_12407.eventually_not_isAdmissibleFreq_zero`,
  `Papers.arxiv_2509_12407.msmSpiralPlus_eq_of_isAdmissibleFreq`,
  `Papers.arxiv_2509_12407.counterexample_eigenvk_sign`,
  `Papers.arxiv_2509_12407.exists_admissibleFreq_of_im_neg_on`,
  `Papers.arxiv_2509_12407.exists_admissibleFreq_of_large`.

## Source correspondence

Corresponds to `IDRM.tex`:
- `\label{eq:eigenf>}`, `\label{eq:lambda12}`
  (`lines 290–327`, `600–619`): `betaPlus`, `betaMinus`, `eq_sub_conj_iff_re_eq_half`,
  `msmSpiralPlus`, `msmSpiralMinus`, `msmSpiralMinus_eq_conj_msmSpiralPlus`,
  `msmSpiralPlus_eq_ofReal_iff`, `msmSpiralPlus_zero`, `msmSpiralPlus_zero_re_pos`,
  `msmSpiralPlus_zero_eq_principalEigenvalue`.
- `\label{eq:test}`, `\label{eq:rhs}` (`lines 575–598`): `msmEigenfn`,
  `msmEigenfn_eq_paired_branch`, `msmIntegralOp_msmEigenfn`, `msmEigenfn_leading_asymp_match`,
  `norm_msmIntegralOp_msmEigenfn_sub_leading_le`, `norm_msmIntegralOp_msmEigenfn_sub_le`,
  `tendsto_sqrt_mul_msmIntegralOp_msmEigenfn_sub`.
- `\label{eq:eigenvk}`, `\label{Seq:intersection}`
  (`lines 304–314`, `606–654`): `argNegPi`, `IsAdmissibleFreq`, `isAdmissibleFreq_one_zero`,
  `not_isAdmissibleFreq_zero_of_im_neg_on`, `eventually_not_isAdmissibleFreq_zero`,
  `msmSpiralPlus_eq_of_isAdmissibleFreq`, `counterexample_eigenvk_sign`,
  `exists_admissibleFreq_of_im_neg_on`, `exists_admissibleFreq_of_large`.

## Formalization Notes

1. Equations `\eqref{eq:eigenvk}` (`IDRM.tex`, line 305) and `\eqref{Seq:eigenvk}` (`IDRM.tex`,
   line 622) print the sign factor `(-1)^k` instead of `(-1)^{k + 1}` when substituting
   `arg Γ(-α / 2 + i ω_k) = (ω_k / α) ln n - k π` into
   `λ_k = -α Γ(-α / 2 - i ω_k) √n exp(i (ω_k / α) ln n)`. Because of the leading minus sign `-α`
   in `\eqref{eq:lambda12}`, the phase cancellation produces `-(-1)^k = (-1)^{k + 1}`. At `k = 1`
   and `ω_1 = 0`, `(-1)^1` gives a strictly negative value contradicting `λ_1 > 0`
   (`counterexample_eigenvk_sign`), whereas `(-1)^{k + 1}` gives the exact spiral value for all
   `k` (`msmSpiralPlus_eq_of_isAdmissibleFreq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Filter Set Topology
open scoped Real ComplexConjugate

/-! ### 1. Complex Scaling Exponents and Logarithmic Spirals -/

/-- Upper complex scaling exponent `β⁺ = α / 2 + i * ω`. -/
def betaPlus (α ω : ℝ) : ℂ := ((α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I

/-- Lower complex scaling exponent `β⁻ = α / 2 - i * ω`. -/
def betaMinus (α ω : ℝ) : ℂ := ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I

/-- Definitional formula for `betaPlus`. -/
theorem betaPlus_def (α ω : ℝ) :
    betaPlus α ω = ((α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
  rfl

/-- Definitional formula for `betaMinus`. -/
theorem betaMinus_def (α ω : ℝ) :
    betaMinus α ω = ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I := by
  rfl

/-- Real part of `betaPlus α ω`. -/
@[simp] theorem betaPlus_re (α ω : ℝ) : (betaPlus α ω).re = α / 2 := by
  rw [betaPlus_def]; simp

/-- Imaginary part of `betaPlus α ω`. -/
@[simp] theorem betaPlus_im (α ω : ℝ) : (betaPlus α ω).im = ω := by
  rw [betaPlus_def]; simp

/-- Real part of `betaMinus α ω`. -/
@[simp] theorem betaMinus_re (α ω : ℝ) : (betaMinus α ω).re = α / 2 := by
  rw [betaMinus_def]; simp

/-- Imaginary part of `betaMinus α ω`. -/
@[simp] theorem betaMinus_im (α ω : ℝ) : (betaMinus α ω).im = -ω := by
  rw [betaMinus_def]; simp

/-- Complex conjugate of `betaPlus α ω` equals `betaMinus α ω`. -/
@[simp] theorem conj_betaPlus (α ω : ℝ) : conj (betaPlus α ω) = betaMinus α ω := by
  apply Complex.ext <;> simp

/-- Complex conjugate of `betaMinus α ω` equals `betaPlus α ω`. -/
@[simp] theorem conj_betaMinus (α ω : ℝ) : conj (betaMinus α ω) = betaPlus α ω := by
  apply Complex.ext <;> simp

/-- Characterization of complex exponent matching: direct self-matching `γ + i ω = α - (γ + i ω)`
forces `γ = α / 2` and `ω = 0` (the principal real mode), whereas conjugate-branch matching
`γ + i ω = α - (γ - i ω)` holds if and only if `γ = α / 2` with arbitrary real frequency `ω`. -/
theorem eq_sub_conj_iff_re_eq_half (α γ ω : ℝ) :
    (((γ : ℂ) + (ω : ℂ) * Complex.I = (α : ℂ) - ((γ : ℂ) + (ω : ℂ) * Complex.I) ↔
        γ = α / 2 ∧ ω = 0) ∧
      ((γ : ℂ) + (ω : ℂ) * Complex.I = (α : ℂ) - ((γ : ℂ) - (ω : ℂ) * Complex.I) ↔
        γ = α / 2)) := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, ⟨fun h ↦ ?_, ?_⟩⟩
  · have hre : γ = α - γ := by simpa using congrArg Complex.re h
    have him : ω = -ω := by simpa using congrArg Complex.im h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    push_cast; ring
  · have hre : γ = α - γ := by simpa using congrArg Complex.re h
    linarith
  · rintro rfl
    push_cast; ring

/-- Upper logarithmic spiral `σ⁺(ω) = -α Γ(-α / 2 - i ω) √n exp(i (ω / α) log n)`. -/
def msmSpiralPlus (α : ℝ) (n : ℕ) (ω : ℝ) : ℂ :=
  -(α : ℂ) * Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * (Real.sqrt n : ℂ) *
    Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)

/-- Lower logarithmic spiral `σ⁻(ω) = -α Γ(-α / 2 + i ω) √n exp(-i (ω / α) log n)`. -/
def msmSpiralMinus (α : ℝ) (n : ℕ) (ω : ℝ) : ℂ :=
  -(α : ℂ) * Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) * (Real.sqrt n : ℂ) *
    Complex.exp (-(((ω / α * Real.log n : ℝ) : ℂ) * Complex.I))

/-- Definitional formula for `msmSpiralPlus`. -/
theorem msmSpiralPlus_def (α : ℝ) (n : ℕ) (ω : ℝ) :
    msmSpiralPlus α n ω = -(α : ℂ) * Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
      (Real.sqrt n : ℂ) * Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Definitional formula for `msmSpiralMinus`. -/
theorem msmSpiralMinus_def (α : ℝ) (n : ℕ) (ω : ℝ) :
    msmSpiralMinus α n ω = -(α : ℂ) * Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) *
      (Real.sqrt n : ℂ) * Complex.exp (-(((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) := by
  rfl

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

private lemma neg_mul_Gamma_neg_half_eq {α : ℝ} (hα0 : 0 < α) :
    -α * Real.Gamma (-(α / 2)) = 2 * Real.Gamma (1 - α / 2) := by
  have hrec := Real.Gamma_add_one (by linarith : -(α / 2) ≠ 0)
  rw [show -(α / 2) + 1 = 1 - α / 2 by ring] at hrec; linarith

private lemma Gamma_neg_half_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (-(α / 2)) < 0 := by
  nlinarith [Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α / 2), neg_mul_Gamma_neg_half_eq hα0]

private lemma ofReal_rpow_cpow {a b : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a ^ b : ℝ) : ℂ) ^ z = (a : ℂ) ^ ((b : ℂ) * z) := by
  have hne1 : ((a ^ b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne'
  rw [Complex.cpow_def_of_ne_zero hne1,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (Real.rpow_pos_of_pos ha b).le, Real.log_rpow ha,
    ← Complex.ofReal_log ha.le]
  congr 1; push_cast; ring

private lemma conj_ofReal_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    conj ((x : ℂ) ^ z) = (x : ℂ) ^ conj z := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  simpa only [Complex.conj_ofReal] using (Complex.cpow_conj (x : ℂ) z harg).symm

/-- Conjugation symmetry `σ⁻(ω) = conj (σ⁺(ω))` between the two logarithmic spirals. -/
theorem msmSpiralMinus_eq_conj_msmSpiralPlus (α : ℝ) (n : ℕ) (ω : ℝ) :
    msmSpiralMinus α n ω = conj (msmSpiralPlus α n ω) := by
  rw [msmSpiralMinus_def, msmSpiralPlus_def]; simp only [map_mul, map_neg, Complex.conj_ofReal]
  have hG : Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I) =
      conj (Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I)) := by
    rw [← Complex.Gamma_conj]; congr 1
    simp only [map_sub, map_neg, Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg,
      sub_neg_eq_add]
  rw [hG, show Complex.exp (-(((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) =
      conj (Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) by
    rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]]

/-- Characterization of real-axis intersections of the logarithmic spiral `σ⁺(ω)`. -/
theorem msmSpiralPlus_eq_ofReal_iff {α : ℝ} {n : ℕ} {ω lam : ℝ} :
    msmSpiralPlus α n ω = (lam : ℂ) ↔
      (msmSpiralPlus α n ω).im = 0 ∧ lam = (msmSpiralPlus α n ω).re :=
  ⟨fun h ↦ by rw [h]; exact ⟨Complex.ofReal_im lam, (Complex.ofReal_re lam).symm⟩,
   fun ⟨him, hre⟩ ↦ by apply Complex.ext <;> simp [hre, him]⟩

/-- At `ω = 0`, the upper logarithmic spiral evaluates to `-α Γ(-α / 2) √n`. -/
theorem msmSpiralPlus_zero (α : ℝ) (n : ℕ) :
    msmSpiralPlus α n 0 = ((-α * Real.Gamma (-(α / 2)) * Real.sqrt n : ℝ) : ℂ) := by
  rw [msmSpiralPlus_def]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_div, Complex.exp_zero, mul_one]
  rw [show Complex.Gamma (-(α / 2 : ℝ) : ℂ) = (Real.Gamma (-(α / 2)) : ℂ) by
    rw [← Complex.ofReal_neg, Complex.Gamma_ofReal]]; push_cast; ring

/-- Agreement of the logarithmic spiral at `ω = 0` with `principalEigenvalue α n`. -/
theorem msmSpiralPlus_zero_eq_principalEigenvalue (α : ℝ) (n : ℕ) :
    msmSpiralPlus α n 0 = (principalEigenvalue α n : ℂ) := by
  rw [msmSpiralPlus_zero, principalEigenvalue_def]

/-- Strict positivity of `(msmSpiralPlus α n 0).re` for `0 < α < 1` and `1 ≤ n`. -/
theorem msmSpiralPlus_zero_re_pos {α : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hn : 1 ≤ n) :
    0 < (msmSpiralPlus α n 0).re := by
  rw [msmSpiralPlus_zero_eq_principalEigenvalue, Complex.ofReal_re]
  exact principalEigenvalue_pos hα0 hα1 hn

/-! ### 2. Paired-Branch Continuum Eigenfunction and Quantitative Operator Asymptotics -/

/-- Real-valued continuum eigenfunction `ν(x)` at tail index `α` and oscillatory frequency `ω`. -/
def msmEigenfn (α ω x : ℝ) : ℝ :=
  (x ^ (α / 2) / α) * ((((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
    Complex.Gamma (1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
    (x : ℂ) ^ ((ω : ℂ) * Complex.I)).re

/-- Definitional formula for `msmEigenfn`. -/
theorem msmEigenfn_def (α ω x : ℝ) :
    msmEigenfn α ω x = (x ^ (α / 2) / α) * ((((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
      Complex.Gamma (1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
      (x : ℂ) ^ ((ω : ℂ) * Complex.I)).re := by
  rfl

/-- Representation of `msmEigenfn α ω x` for `0 < x` as the conjugate-symmetric linear combination
`(1 / 2) [Γ(1 - β⁻) ν_{α, β⁺}(x) + Γ(1 - β⁺) ν_{α, β⁻}(x)]` of `msmTestFn`. -/
theorem msmEigenfn_eq_paired_branch {α ω x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℂ) * (Complex.Gamma (1 - betaMinus α ω) * msmTestFn α (betaPlus α ω) x +
      Complex.Gamma (1 - betaPlus α ω) * msmTestFn α (betaMinus α ω) x) =
      (msmEigenfn α ω x : ℂ) := by
  rw [msmTestFn_apply, msmTestFn_apply]
  set T : ℂ := Complex.Gamma (1 - betaPlus α ω) *
    ((betaMinus α ω / (α : ℂ)) * (x : ℂ) ^ ((α : ℂ) - betaMinus α ω))
  have hTconj : Complex.Gamma (1 - betaMinus α ω) *
      ((betaPlus α ω / (α : ℂ)) * (x : ℂ) ^ ((α : ℂ) - betaPlus α ω)) = conj T := by
    dsimp only [T]; simp only [map_mul, map_div₀, Complex.conj_ofReal, conj_betaMinus,
      conj_ofReal_cpow hx, map_sub, map_one, conj_betaPlus, ← Complex.Gamma_conj]
  have hsplit : (x : ℂ) ^ ((α : ℂ) - betaMinus α ω) =
      ((x ^ (α / 2) : ℝ) : ℂ) * (x : ℂ) ^ ((ω : ℂ) * Complex.I) := by
    rw [show (α : ℂ) - betaMinus α ω = ((α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I by
      rw [betaMinus_def]; push_cast; ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_cpow hx.le]
  have hT_re : T.re = msmEigenfn α ω x := by
    rw [msmEigenfn_def, show T = ((x ^ (α / 2) / α : ℝ) : ℂ) *
        ((((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
          Complex.Gamma (1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) *
          (x : ℂ) ^ ((ω : ℂ) * Complex.I)) by
      dsimp only [T]; rw [hsplit, show 1 - betaPlus α ω =
          1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I by rw [betaPlus_def]; ring,
        betaMinus_def, Complex.ofReal_div (x ^ (α / 2)) α]; ring, Complex.re_ofReal_mul]
  rw [hTconj, show conj T + T = ((2 * T.re : ℝ) : ℂ) by apply Complex.ext <;> [simp; simp]; ring,
    hT_re]
  apply Complex.ext <;> simp

/-- Exact action of `msmIntegralOp` on `msmEigenfn α ω` expressed via `paretoLaplaceTransform` at
the complex conjugate exponents `betaPlus α ω` and `betaMinus α ω`. -/
theorem msmIntegralOp_msmEigenfn {α ω ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hx : 0 < x) :
    msmIntegralOp α ε (fun y ↦ (msmEigenfn α ω y : ℂ)) x =
      (1 / 2 : ℂ) * Complex.Gamma (1 - betaMinus α ω) *
        (1 - paretoLaplaceTransform (betaPlus α ω) (ε * x)) +
      (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) *
        (1 - paretoLaplaceTransform (betaMinus α ω) (ε * x)) := by
  let c₁ : ℂ := (1 / 2 : ℂ) * Complex.Gamma (1 - betaMinus α ω)
  let c₂ : ℂ := (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω)
  have hre_p : 0 < (betaPlus α ω).re := by simp [hα]
  have hre_m : 0 < (betaMinus α ω).re := by simp [hα]
  have hcongr : msmIntegralOp α ε (fun y ↦ (msmEigenfn α ω y : ℂ)) x =
      msmIntegralOp α ε
        (fun y ↦ c₁ * msmTestFn α (betaPlus α ω) y + c₂ * msmTestFn α (betaMinus α ω) y) x := by
    refine msmIntegralOp_congr α ε x fun y (hy : 0 < y) ↦ ?_
    rw [← msmEigenfn_eq_paired_branch hy]
    dsimp only [c₁, c₂]; ring
  have hint₁ := integrableOn_msmIntegralOp_const_mul c₁
    (integrableOn_msmIntegralOp_msmTestFn hα hre_p hε hx)
  have hint₂ := integrableOn_msmIntegralOp_const_mul c₂
    (integrableOn_msmIntegralOp_msmTestFn hα hre_m hε hx)
  rw [hcongr, msmIntegralOp_add α ε x hint₁ hint₂, msmIntegralOp_const_mul,
    msmIntegralOp_const_mul, msmIntegralOp_msmTestFn hα hre_p hε hx,
    msmIntegralOp_msmTestFn hα hre_m hε hx]

/-- Exact leading-term asymptotic matching between `(1 / 2) Γ(1 - β⁺) Γ(1 - β⁻) ((ε_n x)^{β⁺} +
(ε_n x)^{β⁻})` and `(lam / n) * msmEigenfn α ω x` whenever `msmSpiralPlus α n ω = (lam : ℂ)`. -/
theorem msmEigenfn_leading_asymp_match {α ω x lam : ℝ} {n : ℕ} (hα : 0 < α) (hn : 1 ≤ n)
    (hx : 0 < x) (hlam : msmSpiralPlus α n ω = (lam : ℂ)) :
    ((Complex.Gamma (1 - betaPlus α ω) * Complex.Gamma (1 - betaMinus α ω) / 2) *
      (((msmScale α n * x : ℝ) : ℂ) ^ (betaPlus α ω) +
        ((msmScale α n * x : ℝ) : ℂ) ^ (betaMinus α ω))).re =
      (lam / (n : ℝ)) * msmEigenfn α ω x := by
  rw [msmScale_def]
  set t : ℝ := (n : ℝ) ^ (-(1 / α)) * x
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hn_pos _) hx
  set A : ℂ := Complex.Gamma (1 - betaPlus α ω)
  have hAconj : Complex.Gamma (1 - betaMinus α ω) = conj A := by
    dsimp only [A]; rw [← Complex.Gamma_conj]; congr 1; simp
  have hsym : ((A * conj A / 2) * ((t : ℂ) ^ (betaPlus α ω) + (t : ℂ) ^ (betaMinus α ω))).re =
      (A * conj A * (t : ℂ) ^ (betaMinus α ω)).re := by
    have hadd : conj ((t : ℂ) ^ betaMinus α ω) + (t : ℂ) ^ betaMinus α ω =
        ((2 * ((t : ℂ) ^ betaMinus α ω).re : ℝ) : ℂ) := by
      apply Complex.ext <;> [simp; simp]; ring
    rw [show (t : ℂ) ^ (betaPlus α ω) = conj ((t : ℂ) ^ (betaMinus α ω)) by
        rw [conj_ofReal_cpow ht_pos, conj_betaMinus], hadd, Complex.mul_conj,
      show ((Complex.normSq A : ℝ) : ℂ) / 2 * ((2 * ((t : ℂ) ^ betaMinus α ω).re : ℝ) : ℂ) =
        (((Complex.normSq A * ((t : ℂ) ^ betaMinus α ω).re : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re, Complex.re_ofReal_mul]
  rw [hAconj, hsym]
  have hrec : A = (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
      Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) := by
    dsimp only [A]
    rw [betaPlus_def, show 1 - (((α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I) =
      (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) + 1 by ring]
    exact Complex.Gamma_add_one _ (neg_half_alpha_sub_mul_I_ne_zero hα ω)
  have ht_split : (t : ℂ) ^ (betaMinus α ω) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) *
      ((x ^ (α / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-(ω : ℂ) * Complex.I) := by
    dsimp only [t]
    have hn_cne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hpow_n : (((n : ℝ) ^ (-(1 / α)) : ℝ) : ℂ) ^ (betaMinus α ω) =
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) := by
      rw [ofReal_rpow_cpow hn_pos, show ((-(1 / α) : ℝ) : ℂ) * betaMinus α ω =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (((ω / α : ℝ) : ℂ) * Complex.I) by
            rw [betaMinus_def]; push_cast; field_simp [hα.ne']; ring,
        Complex.cpow_add _ _ hn_cne, ← Complex.ofReal_cpow hn_pos.le,
        Complex.cpow_def_of_ne_zero hn_cne, ← Complex.ofReal_log hn_pos.le]
      congr 2; push_cast; ring
    have hpow_x : (x : ℂ) ^ (betaMinus α ω) =
        ((x ^ (α / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-(ω : ℂ) * Complex.I) := by
      rw [betaMinus_def, sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_cpow hx.le, neg_mul]
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Real.rpow_pos_of_pos hn_pos _).le hx.le, hpow_n, hpow_x]
    ring
  have hGamma_spiral : -Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
      Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((lam / (α * (n : ℝ)) : ℝ) : ℂ) := by
    have hnrc : (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt n : ℂ) = 1 := by
      exact_mod_cast (show ((n : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt n = 1 by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num)
    have hns : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hn_pos.le
    have hc : (α : ℂ) * (n : ℂ) ≠ 0 := by
      have hs_ne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
      rw [← hns]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') (mul_ne_zero hs_ne hs_ne)
    rw [show ((lam / (α * (n : ℝ)) : ℝ) : ℂ) = (lam : ℂ) / ((α : ℂ) * (n : ℂ)) by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast], eq_div_iff hc]
    calc -Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
          Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((α : ℂ) * (n : ℂ))
        = (-(α : ℂ) * Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) * (Real.sqrt n : ℂ) *
            Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) *
            ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt n : ℂ)) := by rw [← hns]; ring
      _ = (lam : ℂ) := by rw [← msmSpiralPlus_def, hlam, hnrc, mul_one]
  have hprod_eq : A * conj A * (t : ℂ) ^ (betaMinus α ω) =
      ((lam / (n : ℝ) * (x ^ (α / 2) / α) : ℝ) : ℂ) *
        conj ((((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) * A *
          (x : ℂ) ^ ((ω : ℂ) * Complex.I)) := by
    have hconj_rhs : conj ((((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I) * A *
        (x : ℂ) ^ ((ω : ℂ) * Complex.I)) = (((α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * conj A *
          (x : ℂ) ^ (-(ω : ℂ) * Complex.I) := by
      simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add,
        conj_ofReal_cpow hx, neg_mul]
    rw [hconj_rhs, ht_split, show A * conj A * ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) *
        ((x ^ (α / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-(ω : ℂ) * Complex.I)) =
        (-Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) *
          Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * ((x ^ (α / 2) : ℝ) : ℂ) *
          ((((α / 2 : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * conj A *
            (x : ℂ) ^ (-(ω : ℂ) * Complex.I)) by rw [hrec]; ring, hGamma_spiral]
    push_cast; ring
  rw [hprod_eq, Complex.re_ofReal_mul, Complex.conj_re, msmEigenfn_def]
  dsimp only [A]; rw [show 1 - betaPlus α ω = 1 - ((α / 2 : ℝ) : ℂ) - (ω : ℂ) * Complex.I by
    rw [betaPlus_def]; ring]; ring

/-- Quantitative small-scale remainder bound for `msmIntegralOp` applied to `msmEigenfn` around
its leading conjugate-branch asymptotic at arbitrary frequency `ω : ℝ`. -/
theorem norm_msmIntegralOp_msmEigenfn_sub_leading_le {α ω x : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 1 ≤ n) (hx : 0 < x) :
    ‖msmIntegralOp α (msmScale α n) (fun y ↦ (msmEigenfn α ω y : ℂ)) x -
        (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Complex.Gamma (1 - betaMinus α ω) *
          (((msmScale α n * x : ℝ) : ℂ) ^ betaPlus α ω +
            ((msmScale α n * x : ℝ) : ℂ) ^ betaMinus α ω)‖ ≤
      ‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * (msmScale α n * x) := by
  have hε : 0 < msmScale α n := msmScale_pos hn
  have ht : 0 < msmScale α n * x := mul_pos hε hx
  have hbp : (betaPlus α ω).re < 1 := by simp; linarith
  have hbm : (betaMinus α ω).re < 1 := by simp; linarith
  rw [msmIntegralOp_msmEigenfn hα0 hε hx]
  let Rp : ℂ := (1 - paretoLaplaceTransform (betaPlus α ω) (msmScale α n * x)) -
    ((msmScale α n * x : ℝ) : ℂ) ^ betaPlus α ω * Complex.Gamma (1 - betaPlus α ω)
  let Rm : ℂ := (1 - paretoLaplaceTransform (betaMinus α ω) (msmScale α n * x)) -
    ((msmScale α n * x : ℝ) : ℂ) ^ betaMinus α ω * Complex.Gamma (1 - betaMinus α ω)
  have hsplit :
      ((1 / 2 : ℂ) * Complex.Gamma (1 - betaMinus α ω) *
          (1 - paretoLaplaceTransform (betaPlus α ω) (msmScale α n * x)) +
        (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) *
          (1 - paretoLaplaceTransform (betaMinus α ω) (msmScale α n * x))) -
        (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Complex.Gamma (1 - betaMinus α ω) *
          (((msmScale α n * x : ℝ) : ℂ) ^ betaPlus α ω +
            ((msmScale α n * x : ℝ) : ℂ) ^ betaMinus α ω) =
        (1 / 2 : ℂ) * Complex.Gamma (1 - betaMinus α ω) * Rp +
          (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Rm := by
    dsimp only [Rp, Rm]; ring
  have hG_norm : ‖Complex.Gamma (1 - betaMinus α ω)‖ = ‖Complex.Gamma (1 - betaPlus α ω)‖ := by
    have hconj : Complex.Gamma (1 - betaMinus α ω) = conj (Complex.Gamma (1 - betaPlus α ω)) := by
      rw [← Complex.Gamma_conj]; congr 1; simp
    rw [hconj, Complex.norm_conj]
  have hbp_le : ‖Rp‖ ≤ (1 + 1 / (1 - α / 2)) * (msmScale α n * x) := by
    simpa [Rp] using norm_one_sub_paretoLaplaceTransform_sub_le hbp ht
  have hbm_le : ‖Rm‖ ≤ (1 + 1 / (1 - α / 2)) * (msmScale α n * x) := by
    simpa [Rm] using norm_one_sub_paretoLaplaceTransform_sub_le hbm ht
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hsplit]
  calc ‖(1 / 2 : ℂ) * Complex.Gamma (1 - betaMinus α ω) * Rp +
          (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Rm‖
    _ ≤ ‖(1 / 2 : ℂ) * Complex.Gamma (1 - betaMinus α ω) * Rp‖ +
          ‖(1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Rm‖ := norm_add_le _ _
    _ = (1 / 2 * ‖Complex.Gamma (1 - betaPlus α ω)‖) * ‖Rp‖ +
          (1 / 2 * ‖Complex.Gamma (1 - betaPlus α ω)‖) * ‖Rm‖ := by
        simp only [norm_mul, hhalf_norm, hG_norm]
    _ ≤ (1 / 2 * ‖Complex.Gamma (1 - betaPlus α ω)‖) *
          ((1 + 1 / (1 - α / 2)) * (msmScale α n * x)) +
        (1 / 2 * ‖Complex.Gamma (1 - betaPlus α ω)‖) *
          ((1 + 1 / (1 - α / 2)) * (msmScale α n * x)) := by
        gcongr
    _ = ‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * (msmScale α n * x) := by ring

/-- End-to-end quantitative continuum eigenmode remainder bound: when `msmSpiralPlus α n ω = lam`
lies on the real axis, `msmIntegralOp α (msmScale α n)` approximates
`(lam / n) * msmEigenfn α ω x` within `‖Γ(1 - β⁺)‖ * (1 + 1 / (1 - α / 2)) * (msmScale α n * x)`.
-/
theorem norm_msmIntegralOp_msmEigenfn_sub_le {α ω x lam : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 1 ≤ n) (hx : 0 < x)
    (hlam : msmSpiralPlus α n ω = (lam : ℂ)) :
    ‖msmIntegralOp α (msmScale α n) (fun y ↦ (msmEigenfn α ω y : ℂ)) x -
        ((lam / (n : ℝ) * msmEigenfn α ω x : ℝ) : ℂ)‖ ≤
      ‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * (msmScale α n * x) := by
  have ht : 0 < msmScale α n * x := mul_pos (msmScale_pos hn) hx
  let L : ℂ :=
    (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Complex.Gamma (1 - betaMinus α ω) *
      (((msmScale α n * x : ℝ) : ℂ) ^ betaPlus α ω +
        ((msmScale α n * x : ℝ) : ℂ) ^ betaMinus α ω)
  have hL_conj : conj L = L := by
    dsimp only [L]
    have hG₁ : conj (Complex.Gamma (1 - betaPlus α ω)) = Complex.Gamma (1 - betaMinus α ω) := by
      rw [← Complex.Gamma_conj]; congr 1; simp
    have hG₂ : conj (Complex.Gamma (1 - betaMinus α ω)) = Complex.Gamma (1 - betaPlus α ω) := by
      rw [← Complex.Gamma_conj]; congr 1; simp
    simp only [map_mul, map_div₀, map_one, map_ofNat, map_add, hG₁, hG₂,
      conj_ofReal_cpow ht, conj_betaPlus, conj_betaMinus]
    ring
  have hL_real : L = (L.re : ℂ) := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hL_conj
      simp only [Complex.conj_im] at him
      simp; linarith
  have hL_re : L.re = lam / (n : ℝ) * msmEigenfn α ω x := by
    rw [← msmEigenfn_leading_asymp_match hα0 hn hx hlam]
    dsimp only [L]
    congr 1; ring
  rw [← hL_re, ← hL_real]
  exact norm_msmIntegralOp_msmEigenfn_sub_leading_le hα0 hα1 hn hx

/-- In the infinite-mean Pareto regime `0 < α < 1`, the `√n`-rescaled continuum operator remainder
vanishes as `n → ∞` because `√n * n^{-1 / α} = n^{1 / 2 - 1 / α} → 0`. -/
theorem tendsto_sqrt_mul_msmIntegralOp_msmEigenfn_sub {α ω x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Tendsto
      (fun n : ℕ ↦
        (Real.sqrt n : ℂ) *
          (msmIntegralOp α (msmScale α n) (fun y ↦ (msmEigenfn α ω y : ℂ)) x -
            (1 / 2 : ℂ) * Complex.Gamma (1 - betaPlus α ω) * Complex.Gamma (1 - betaMinus α ω) *
              (((msmScale α n * x : ℝ) : ℂ) ^ betaPlus α ω +
                ((msmScale α n * x : ℝ) : ℂ) ^ betaMinus α ω)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := ‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * x
  have hexp_pos : 0 < 1 / α - 1 / 2 := by
    have h1 : 1 < 1 / α := (one_lt_div hα0).mpr hα1
    linarith
  have hpow : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / α - 1 / 2))) atTop (𝓝 0) := by
    simpa using ((_root_.tendsto_rpow_neg_atTop hexp_pos).comp
      tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n (hn : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
  have hle := mul_le_mul_of_nonneg_left
    (norm_msmIntegralOp_msmEigenfn_sub_leading_le (ω := ω) hα0 hα1 hn hx) (Real.sqrt_nonneg n)
  have hrpow : Real.sqrt n * msmScale α n = (n : ℝ) ^ (-(1 / α - 1 / 2)) := by
    rw [Real.sqrt_eq_rpow, msmScale_def, ← Real.rpow_add hn_pos]
    congr 1; ring
  refine hle.trans_eq ?_
  dsimp only [C]
  calc Real.sqrt n *
        (‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * (msmScale α n * x))
    _ = (‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * x) *
          (Real.sqrt n * msmScale α n) := by ring
    _ = (‖Complex.Gamma (1 - betaPlus α ω)‖ * (1 + 1 / (1 - α / 2)) * x) *
          (n : ℝ) ^ (-(1 / α - 1 / 2)) := by rw [hrpow]

/-! ### 3. Half-Open Principal Argument and Admissible Frequencies -/

/-- Principal argument taking values in `[-π, π)`, mapping negative real numbers to `-π`. -/
def argNegPi (z : ℂ) : ℝ := if z.arg = Real.pi then -Real.pi else z.arg

/-- Definitional formula for `argNegPi`. -/
theorem argNegPi_def (z : ℂ) :
    argNegPi z = if z.arg = Real.pi then -Real.pi else z.arg := by
  rfl

/-- Every value of `argNegPi` lies in the half-open interval `[-π, π)`. -/
theorem argNegPi_mem_Ico (z : ℂ) : argNegPi z ∈ Set.Ico (-Real.pi) Real.pi := by
  rw [argNegPi_def]; have h := Complex.arg_mem_Ioc z
  split_ifs with hpi
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · exact ⟨h.1.le, lt_of_le_of_ne h.2 hpi⟩

/-- Polar decomposition `z = ‖z‖ * exp(i * argNegPi z)` using the `[-π, π)` branch `argNegPi`. -/
theorem norm_mul_exp_argNegPi_mul_I (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp ((argNegPi z : ℂ) * Complex.I) := by
  rw [argNegPi_def]
  split_ifs with hpi
  · have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
    rw [hexp, ← hpi]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  · exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- On the negative real axis, `argNegPi` evaluates to `-π`. -/
@[simp] theorem argNegPi_ofReal_neg {x : ℝ} (hx : x < 0) : argNegPi (x : ℂ) = -Real.pi := by
  rw [argNegPi_def, Complex.arg_ofReal_of_neg hx, ite_eq_left_iff]; exact fun h ↦ absurd rfl h

/-- On the nonnegative real axis, `argNegPi` evaluates to `0`. -/
@[simp] theorem argNegPi_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : argNegPi (x : ℂ) = 0 := by
  rw [argNegPi_def, Complex.arg_ofReal_of_nonneg hx, ite_eq_right_iff]
  exact fun h ↦ absurd h Real.pi_ne_zero.symm

/-- Agreement of `argNegPi` with `Complex.arg` on `Complex.slitPlane`. -/
theorem argNegPi_eq_arg_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    argNegPi z = z.arg := by
  rw [argNegPi_def, ite_eq_right_iff]; exact fun h ↦ absurd h (Complex.slitPlane_arg_ne_pi hz)

/-- Admissible frequency condition `argNegPi (Γ(-α / 2 + i ω)) = (ω / α) log n - k π`. -/
def IsAdmissibleFreq (α : ℝ) (n k : ℕ) (ω : ℝ) : Prop :=
  argNegPi (Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)) = ω / α * Real.log n - k * Real.pi

/-- Definitional characterization of `IsAdmissibleFreq`. -/
@[grind =] theorem isAdmissibleFreq_iff (α : ℝ) (n k : ℕ) (ω : ℝ) :
    IsAdmissibleFreq α n k ω ↔
      argNegPi (Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)) =
        ω / α * Real.log n - k * Real.pi := by
  exact Iff.rfl

/-- For `0 < α < 1`, `ω = 0` solves the `k = 1` admissibility equation for every `n : ℕ`. -/
theorem isAdmissibleFreq_one_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    IsAdmissibleFreq α n 1 0 := by
  rw [isAdmissibleFreq_iff]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_div, Nat.cast_one, one_mul, zero_sub]
  rw [← Complex.ofReal_neg, Complex.Gamma_ofReal]
  exact argNegPi_ofReal_neg (Gamma_neg_half_neg hα0 hα1)

/-- Repaired real eigenvalue formula at an admissible frequency: the sign factor is
`(-1)^(k + 1)`, matching the positive principal eigenvalue at `k = 1, ω = 0`. -/
theorem msmSpiralPlus_eq_of_isAdmissibleFreq {α : ℝ} {n k : ℕ} {ω : ℝ}
    (hadm : IsAdmissibleFreq α n k ω) :
    msmSpiralPlus α n ω = (((-1 : ℝ) ^ (k + 1) * α *
      ‖Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)‖ * Real.sqrt n : ℝ) : ℂ) := by
  set z : ℂ := Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)
  have hzconj : Complex.Gamma (-(α / 2 : ℝ) - (ω : ℂ) * Complex.I) = conj z := by
    rw [← Complex.Gamma_conj]; congr 1
    simp only [map_add, map_neg, Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg,
      sub_eq_add_neg]
  have hpolar : conj z = (‖z‖ : ℂ) * Complex.exp (-((argNegPi z : ℂ) * Complex.I)) := by
    conv_lhs => rw [norm_mul_exp_argNegPi_mul_I z]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp
  have hexp_prod : Complex.exp (-((argNegPi z : ℂ) * Complex.I)) *
      Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) = (-1 : ℂ) ^ k := by
    have hadm' : argNegPi z = ω / α * Real.log n - (k : ℝ) * Real.pi :=
      (isAdmissibleFreq_iff α n k ω).mp hadm
    rw [← Complex.exp_add, hadm',
      show -(((ω / α * Real.log n - (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) +
        ((ω / α * Real.log n : ℝ) : ℂ) * Complex.I = (k : ℂ) * (Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [msmSpiralPlus_def, hzconj, hpolar, show -(α : ℂ) *
      ((‖z‖ : ℂ) * Complex.exp (-((argNegPi z : ℂ) * Complex.I))) * (Real.sqrt n : ℂ) *
      Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I) = -(α : ℂ) * (‖z‖ : ℂ) *
      (Real.sqrt n : ℂ) * (Complex.exp (-((argNegPi z : ℂ) * Complex.I)) *
        Complex.exp (((ω / α * Real.log n : ℝ) : ℂ) * Complex.I)) by ring, hexp_prod]
  push_cast; rw [pow_succ]; ring

/-- Explicit counterexample refuting the `(-1)^k` sign factor in the eigenvalue formula: at
`α = 1 / 2`, `n = 2`, `k = 1`, `ω = 0`, `IsAdmissibleFreq (1 / 2) 2 1 0` holds, while
`msmSpiralPlus (1 / 2) 2 0` is strictly positive and the `(-1)^1` formula is strictly negative. -/
theorem counterexample_eigenvk_sign :
    IsAdmissibleFreq (1 / 2) 2 1 0 ∧ msmSpiralPlus (1 / 2) 2 0 ≠
      (((-1 : ℝ) ^ 1 * (1 / 2) * ‖Complex.Gamma (-(1 / 4 : ℂ))‖ * Real.sqrt 2 : ℝ) : ℂ) := by
  refine ⟨isAdmissibleFreq_one_zero (by norm_num) (by norm_num) 2, fun heq ↦ ?_⟩
  have hpos := msmSpiralPlus_zero_re_pos (α := 1 / 2) (n := 2) (by norm_num) (by norm_num)
    (by decide)
  have hre := congrArg Complex.re heq; rw [Complex.ofReal_re] at hre
  have hrhs : (-1 : ℝ) ^ 1 * (1 / 2) * ‖Complex.Gamma (-(1 / 4 : ℂ))‖ * Real.sqrt 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _))
      (Real.sqrt_nonneg 2)
  linarith

/-- Non-existence of `k = 0` admissible frequencies on `ω ≥ 0` whenever
`Im Γ(-α / 2 + i t) < 0` on `(0, δ]` and `n > exp (α π / δ)`. -/
theorem not_isAdmissibleFreq_zero_of_im_neg_on {α δ ω : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (him : ∀ t ∈ Set.Ioc 0 δ, (Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).im < 0)
    (hn : Real.exp (α * Real.pi / δ) < (n : ℝ)) (hω : 0 ≤ ω) :
    ¬ IsAdmissibleFreq α n 0 ω := by
  rw [isAdmissibleFreq_iff]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  intro heq
  have hexp_gt_one : 1 < Real.exp (α * Real.pi / δ) :=
    Real.one_lt_exp_iff.mpr (div_pos (mul_pos hα0 Real.pi_pos) hδ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans (hexp_gt_one.trans hn)
  have hlog_gt : α * Real.pi / δ < Real.log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hn
  have hlog_pos : 0 < Real.log n := (div_pos (mul_pos hα0 Real.pi_pos) hδ).trans hlog_gt
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_div] at heq
    rw [← Complex.ofReal_neg, Complex.Gamma_ofReal,
      argNegPi_ofReal_neg (Gamma_neg_half_neg hα0 hα1)] at heq
    linarith [Real.pi_pos]
  · rcases le_or_gt ω δ with hω_le | hω_gt
    · have him_neg := him ω ⟨hω_pos, hω_le⟩
      have harg_neg : argNegPi (Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)) < 0 := by
        rw [argNegPi_eq_arg_of_mem_slitPlane (Or.inr him_neg.ne), Complex.arg_neg_iff]
        exact him_neg
      have hrhs_pos : 0 < ω / α * Real.log n := mul_pos (div_pos hω_pos hα0) hlog_pos
      linarith
    · have harg_lt : argNegPi (Complex.Gamma (-(α / 2 : ℝ) + (ω : ℂ) * Complex.I)) < Real.pi :=
        (argNegPi_mem_Ico _).2
      have hrhs_gt : Real.pi < ω / α * Real.log n := by
        calc Real.pi = (δ / α) * (α * Real.pi / δ) := by field_simp [hα0.ne', hδ.ne']
          _ < (ω / α) * Real.log n := by
              exact mul_lt_mul ((div_lt_div_iff_of_pos_right hα0).mpr hω_gt) hlog_gt.le
                (div_pos (mul_pos hα0 Real.pi_pos) hδ) (div_pos hω_pos hα0).le
      linarith

private lemma neg_half_alpha_re_digamma_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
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

private lemma exists_im_Gamma_neg_on_Ioc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Ioc 0 δ, (Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).im < 0 := by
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
    exact mul_neg_of_neg_of_pos (Gamma_neg_half_neg hα0 hα1)
      (neg_half_alpha_re_digamma_pos hα0 hα1)
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hdiff_im) (gt_mem_nhds hderiv_neg))
  refine ⟨r / 2, half_pos hr_pos, fun t ht ↦ ?_⟩
  have ht_lt : t < r := lt_of_le_of_lt ht.2 (half_lt_self hr_pos)
  have hsl : slope (fun r ↦ (F r).im) 0 t < 0 := hr_lt
    ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1], ht.1.ne'⟩
  have hF0_im : (F 0).im = 0 := by
    simp only [F, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_neg, Complex.Gamma_ofReal, Complex.ofReal_im]
  rw [slope_def_field, hF0_im, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hsl; exact hsl

/-- For every `0 < α < 1`, there is no nonnegative solution `ω ≥ 0` to `IsAdmissibleFreq α n 0 ω`
for all sufficiently large `n`. -/
theorem eventually_not_isAdmissibleFreq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ω : ℝ, 0 ≤ ω → ¬ IsAdmissibleFreq α n 0 ω := by
  obtain ⟨δ, hδ, him⟩ := exists_im_Gamma_neg_on_Ioc hα0 hα1
  refine ⟨Nat.floor (Real.exp (α * Real.pi / δ)) + 1, fun n hn ω hω ↦ ?_⟩
  have hle : ((Nat.floor (Real.exp (α * Real.pi / δ)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  push_cast at hle
  exact not_isAdmissibleFreq_zero_of_im_neg_on hα0 hα1 hδ him
    ((Nat.lt_floor_add_one (Real.exp (α * Real.pi / δ))).trans_le hle) hω

/-- Intermediate-value existence of an admissible frequency `ω ∈ (0, δ)` for `k ≥ 2` whenever
`Im Γ(-α / 2 + i t) < 0` on `(0, δ]` and `n > exp (α k π / δ)`. -/
theorem exists_admissibleFreq_of_im_neg_on {α δ : ℝ} {k n : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ : 0 < δ)
    (him : ∀ t ∈ Set.Ioc 0 δ, (Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)).im < 0)
    (hk : 2 ≤ k) (hn : Real.exp (α * (k : ℝ) * Real.pi / δ) < (n : ℝ)) :
    ∃ ω ∈ Set.Ioo 0 δ, IsAdmissibleFreq α n k ω := by
  let F : ℝ → ℂ := fun t ↦ Complex.Gamma (-(α / 2 : ℝ) + (t : ℂ) * Complex.I)
  let f : ℝ → ℝ := fun t ↦ argNegPi (F t)
  let g : ℝ → ℝ := fun t ↦ t / α * Real.log n - (k : ℝ) * Real.pi
  let h : ℝ → ℝ := fun t ↦ g t - f t
  have hF0 : F 0 = (Real.Gamma (-(α / 2)) : ℂ) := by
    simp only [F, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_neg, Complex.Gamma_ofReal]
  have hf0 : f 0 = -Real.pi := by
    dsimp only [f]; rw [hF0]; exact argNegPi_ofReal_neg (Gamma_neg_half_neg hα0 hα1)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
    ContinuousAt.comp (f := fun r : ℝ ↦ (-(α / 2 : ℝ) : ℂ) + (r : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _
        (neg_half_alpha_add_mul_I_ne_neg_nat hα0 hα1 t)).continuousAt
      (Continuous.continuousAt (by fun_prop))
  have hf_cont_pos : ∀ t ∈ Set.Ioc 0 δ, ContinuousWithinAt f (Set.Icc 0 δ) t := fun t ht ↦ by
    have ht_im : (F t).im < 0 := him t ht
    have hev : f =ᶠ[𝓝 t] fun r ↦ (F r).arg := by
      filter_upwards [(Complex.continuous_im.comp hF_cont).continuousAt.tendsto
        (gt_mem_nhds ht_im)] with r hr
      exact argNegPi_eq_arg_of_mem_slitPlane (Or.inr hr.ne)
    exact (((Complex.continuousAt_arg (Or.inr ht_im.ne)).comp hF_cont.continuousAt).congr
      hev.symm).continuousWithinAt
  have hf_cont_zero : ContinuousWithinAt f (Set.Icc 0 δ) 0 := by
    rw [ContinuousWithinAt, hf0, show Set.Icc (0 : ℝ) δ = insert 0 (Set.Ioc 0 δ) by
      ext t; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
      exact ⟨fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h0).elim (fun e ↦ Or.inl e.symm)
          fun hlt ↦ Or.inr ⟨hlt, h1⟩,
        fun h0 ↦ h0.elim (fun e ↦ by subst e; exact ⟨le_rfl, hδ.le⟩)
          fun ⟨hlt, h1⟩ ↦ ⟨hlt.le, h1⟩⟩, nhdsWithin_insert, tendsto_sup]
    refine ⟨by simpa [hf0] using tendsto_pure_nhds f 0, ?_⟩
    exact ((Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (by rw [hF0, Complex.ofReal_re]; exact Gamma_neg_half_neg hα0 hα1)
      (by rw [hF0, Complex.ofReal_im])).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin him⟩)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (argNegPi_eq_arg_of_mem_slitPlane (Or.inr (him t ht).ne)).symm)
  have hf_cont : ContinuousOn f (Set.Icc 0 δ) := fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ hf_cont_zero) fun hp ↦ hf_cont_pos t ⟨hp, ht.2⟩
  have hh_cont : ContinuousOn h (Set.Icc 0 δ) :=
    (show Continuous g by fun_prop).continuousOn.sub hf_cont
  have hh0 : h 0 < 0 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [h, g]; rw [hf0, zero_div, zero_mul, zero_sub]; nlinarith [Real.pi_pos]
  have hhδ : 0 < h δ := by
    have hmul := mul_lt_mul_of_pos_left
      ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hn)).mpr hn) (div_pos hδ hα0)
    rw [show (δ / α) * (α * (k : ℝ) * Real.pi / δ) = (k : ℝ) * Real.pi by
      field_simp [hδ.ne', hα0.ne']] at hmul
    have hfδ : f δ < 0 := by
      dsimp only [f]
      rw [argNegPi_eq_arg_of_mem_slitPlane (Or.inr (him δ ⟨hδ, le_rfl⟩).ne), Complex.arg_neg_iff]
      exact him δ ⟨hδ, le_rfl⟩
    dsimp only [h, g]; linarith
  obtain ⟨ω, hωIcc, hωeq⟩ := intermediate_value_Icc hδ.le hh_cont ⟨hh0.le, hhδ.le⟩
  refine ⟨ω, ⟨lt_of_le_of_ne hωIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hωIcc.2 (by rintro rfl; linarith)⟩, ?_⟩
  rw [isAdmissibleFreq_iff]; exact (sub_eq_zero.mp hωeq).symm

/-- For every `0 < α < 1` and `k ≥ 2`, an admissible frequency `ω > 0` exists for all sufficiently
large `n`. -/
theorem exists_admissibleFreq_of_large {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ω : ℝ, 0 < ω ∧ IsAdmissibleFreq α n k ω := by
  obtain ⟨δ, hδ, him⟩ := exists_im_Gamma_neg_on_Ioc hα0 hα1
  refine ⟨Nat.floor (Real.exp (α * (k : ℝ) * Real.pi / δ)) + 1, fun n hn ↦ ?_⟩
  have hle : ((Nat.floor (Real.exp (α * (k : ℝ) * Real.pi / δ)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  push_cast at hle
  have hn_gt := (Nat.lt_floor_add_one (Real.exp (α * (k : ℝ) * Real.pi / δ))).trans_le hle
  obtain ⟨ω, hω, hadm⟩ := exists_admissibleFreq_of_im_neg_on hα0 hα1 hδ him hk hn_gt
  exact ⟨ω, hω.1, hadm⟩

end Papers.arxiv_2509_12407

end
