module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul E. Barbone (arXiv metadata: Paul E
   Parbone), Mark Spivack, Orsola Rath Spivack, "Convergence analysis of Left-Right splitting
   surface scattering method", arXiv:2508.12342 (v1), https://arxiv.org/abs/2508.12342v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scalar, Vector, and Deflated Shanks Transformations

This module formalizes the scalar, vector, iterated higher-order, and deflated multi-exponential
Shanks sequence transformations and their exact and asymptotic limit-recovery properties under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12342.fwdDiff`: discrete forward difference `S (n + 1) - S n`, together with
  linearity, geometric-mode differences, and telescoping sums.
* `Papers.arxiv_2508_12342.scalarShanksRatio`, `Papers.arxiv_2508_12342.scalarShanksAmp`,
  `Papers.arxiv_2508_12342.scalarShanks`: scalar Shanks transient ratio, transient amplitude, and
  extrapolated limit sequence, with affine invariance, exact recovery of `sLim + α * ρ ^ k`, and
  asymptotic recovery of `sLim` on a convergent background perturbed by a diverging transient
  (`1 < ‖ρ‖`).
* `Papers.arxiv_2508_12342.pointwiseScalarShanks`,
  `Papers.arxiv_2508_12342.twoModeSurfaceSeq`: spatially pointwise scalar Shanks transformation on
  a surface domain and a concrete two-mode surface witness exhibiting localized zero denominators at
  every step despite non-constancy.
* `Papers.arxiv_2508_12342.vectorShanksRatio`, `Papers.arxiv_2508_12342.vectorShanksMode`,
  `Papers.arxiv_2508_12342.vectorShanks`, `Papers.arxiv_2508_12342.iteratedVectorShanks`:
  inner-product vector Shanks transformation and its `m`-fold iterate $\mathcal{G}^m$, with
  `2 * m + 1` stencil locality, exact single-mode recovery, scalar specialization on `𝕜`, rescaled
  mode/ratio asymptotics (`vectorShanksRatio_scale_cancel`, `tendsto_rescaled_mode_and_ratio`,
  `tendsto_vectorShanks_of_eventually_background`), and asymptotic recovery on a convergent vector
  background with a dilating mode.
* `Papers.arxiv_2508_12342.deflatedSeq`, `Papers.arxiv_2508_12342.deflatedMultiSeq`: single-mode
  and `m`-mode exponential deflation sequences, two-mode difference coplanarity, `m`-mode difference
  subspace containment, and exact recovery of the residual mode and limit by deflated vector Shanks.

## Inner-product convention

The source paper takes `<x, y>` to be linear in the first slot `x` and conjugate-linear in the
second slot `y`, writing `<ΔS_{n+1}, ΔS_n> / ‖ΔS_n‖^2` for the vector Shanks ratio. In Mathlib's
`InnerProductSpace 𝕜 E`, `inner 𝕜 a b` is conjugate-linear in `a` and linear in `b`, so the exact
equivalent over `RCLike 𝕜` is `inner 𝕜 (fwdDiff S n) (fwdDiff S (n + 1)) / ‖fwdDiff S n‖^2`.

## Source correspondence

* Section 5.1 (`\label{shanks}`, Eqs. `\label{shanks1}`–`\label{scalarshanks}`, lines 612–646):
  `scalarShanksRatio`, `scalarShanksAmp`, `scalarShanks`, single-transient exactness, and asymptotic
  validity when `S` is replaced by a convergent sequence and `1 < ‖ρ‖`.
* Section 5.1–5.2 (`\label{vshanks}`, Eqs. `\label{v1}`–`\label{vectorshanks}`, lines 697–782):
  `vectorShanksRatio`, `vectorShanksMode`, `vectorShanks`, `iteratedVectorShanks`, stencil locality,
  `pointwiseScalarShanks`, and localized zero-denominator phenomenon (line 763).
* Appendix B (Eqs. `\label{v11}`–`\label{vectorshanks2}`, lines 975–1018): `deflatedSeq`,
  `deflatedMultiSeq`, difference coplanarity, and deflated vector Shanks exactness.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_12342

/-! ### Forward differences -/

section ForwardDiff

/-- Forward difference operator `(ΔS)_n = S (n + 1) - S n` on sequences in an additive group. -/
def fwdDiff {M : Type*} [AddCommGroup M] (S : ℕ → M) (n : ℕ) : M :=
  S (n + 1) - S n

theorem fwdDiff_def {M : Type*} [AddCommGroup M] (S : ℕ → M) (n : ℕ) :
    fwdDiff S n = S (n + 1) - S n := rfl

@[simp]
theorem fwdDiff_const {M : Type*} [AddCommGroup M] (c : M) (n : ℕ) :
    fwdDiff (fun _ ↦ c) n = 0 := sub_self c

@[simp]
theorem fwdDiff_const_add {M : Type*} [AddCommGroup M] (c : M) (S : ℕ → M) (n : ℕ) :
    fwdDiff (fun k ↦ c + S k) n = fwdDiff S n := by
  simp [fwdDiff, add_sub_add_left_eq_sub]

@[simp]
theorem fwdDiff_add_const {M : Type*} [AddCommGroup M] (S : ℕ → M) (c : M) (n : ℕ) :
    fwdDiff (fun k ↦ S k + c) n = fwdDiff S n := by
  simp [fwdDiff, add_sub_add_right_eq_sub]

theorem fwdDiff_add {M : Type*} [AddCommGroup M] (S₁ S₂ : ℕ → M) (n : ℕ) :
    fwdDiff (fun k ↦ S₁ k + S₂ k) n = fwdDiff S₁ n + fwdDiff S₂ n := by
  simp [fwdDiff, add_sub_add_comm]

theorem fwdDiff_sub {M : Type*} [AddCommGroup M] (S₁ S₂ : ℕ → M) (n : ℕ) :
    fwdDiff (fun k ↦ S₁ k - S₂ k) n = fwdDiff S₁ n - fwdDiff S₂ n := by
  simp [fwdDiff, sub_sub_sub_comm]

theorem fwdDiff_neg {M : Type*} [AddCommGroup M] (S : ℕ → M) (n : ℕ) :
    fwdDiff (fun k ↦ -S k) n = -fwdDiff S n := by
  rw [fwdDiff, fwdDiff]; abel

theorem fwdDiff_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (c : R) (S : ℕ → M) (n : ℕ) :
    fwdDiff (fun k ↦ c • S k) n = c • fwdDiff S n := by
  simp [fwdDiff, smul_sub]

theorem fwdDiff_geom_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ρ : R) (v : M) (n : ℕ) :
    fwdDiff (fun k ↦ ρ ^ k • v) n = (ρ ^ (n + 1) - ρ ^ n) • v := by
  rw [fwdDiff, sub_smul]

theorem fwdDiff_shift {M : Type*} [AddCommGroup M] (S : ℕ → M) (m n : ℕ) :
    fwdDiff (fun k ↦ S (k + m)) n = fwdDiff S (n + m) := by
  simp [fwdDiff, Nat.add_right_comm]

theorem fwdDiff_fwdDiff {R : Type*} [Ring R] (S : ℕ → R) (n : ℕ) :
    fwdDiff (fwdDiff S) n = S (n + 2) - 2 * S (n + 1) + S n := by
  simp only [fwdDiff, two_mul]; abel

theorem sum_range_fwdDiff {M : Type*} [AddCommGroup M] (S : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, fwdDiff S k = S n - S 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, fwdDiff]; abel

theorem tendsto_fwdDiff_zero_of_tendsto {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {C : ℕ → E} {sLim : E} (hC : Tendsto C atTop (𝓝 sLim)) :
    Tendsto (fwdDiff C) atTop (𝓝 0) := by
  change Tendsto (fun k ↦ C (k + 1) - C k) atTop (𝓝 0)
  simpa [sub_self] using (hC.comp (tendsto_add_atTop_nat 1)).sub hC

end ForwardDiff

/-! ### Scalar Shanks transformation -/

section ScalarShanks

variable {𝕜 : Type*} [Field 𝕜]

/-- Scalar Shanks consecutive forward-difference ratio `ΔS_{n+1} / ΔS_n`. -/
def scalarShanksRatio (S : ℕ → 𝕜) (n : ℕ) : 𝕜 :=
  fwdDiff S (n + 1) / fwdDiff S n

theorem scalarShanksRatio_def (S : ℕ → 𝕜) (n : ℕ) :
    scalarShanksRatio S n = fwdDiff S (n + 1) / fwdDiff S n := rfl

/-- Scalar Shanks transient amplitude estimator `ΔS_n / (ρ ^ (n + 1) - ρ ^ n)`. -/
def scalarShanksAmp (S : ℕ → 𝕜) (ρ : 𝕜) (n : ℕ) : 𝕜 :=
  fwdDiff S n / (ρ ^ (n + 1) - ρ ^ n)

theorem scalarShanksAmp_def (S : ℕ → 𝕜) (ρ : 𝕜) (n : ℕ) :
    scalarShanksAmp S ρ n = fwdDiff S n / (ρ ^ (n + 1) - ρ ^ n) := rfl

/-- First-order scalar Shanks transformation
`(S n * S (n + 2) - S (n + 1) ^ 2) / (S (n + 2) - 2 * S (n + 1) + S n)`. -/
def scalarShanks (S : ℕ → 𝕜) (n : ℕ) : 𝕜 :=
  (S n * S (n + 2) - S (n + 1) ^ 2) / (S (n + 2) - 2 * S (n + 1) + S n)

theorem scalarShanks_def (S : ℕ → 𝕜) (n : ℕ) :
    scalarShanks S n =
      (S n * S (n + 2) - S (n + 1) ^ 2) / (S (n + 2) - 2 * S (n + 1) + S n) := rfl

@[simp]
theorem scalarShanksRatio_const_add (c : 𝕜) (S : ℕ → 𝕜) (n : ℕ) :
    scalarShanksRatio (fun k ↦ c + S k) n = scalarShanksRatio S n := by
  simp [scalarShanksRatio]

@[simp]
theorem scalarShanksAmp_const_add (c : 𝕜) (S : ℕ → 𝕜) (ρ : 𝕜) (n : ℕ) :
    scalarShanksAmp (fun k ↦ c + S k) ρ n = scalarShanksAmp S ρ n := by
  simp [scalarShanksAmp]

/-- Translation equivariance of the scalar Shanks transformation when the second difference is
nonzero. -/
theorem scalarShanks_const_add (c : 𝕜) (S : ℕ → 𝕜) (n : ℕ)
    (hden : S (n + 2) - 2 * S (n + 1) + S n ≠ 0) :
    scalarShanks (fun k ↦ c + S k) n = c + scalarShanks S n := by
  have hden' : c + S (n + 2) - 2 * (c + S (n + 1)) + (c + S n) =
      S (n + 2) - 2 * S (n + 1) + S n := by ring
  have hnum : (c + S n) * (c + S (n + 2)) - (c + S (n + 1)) ^ 2 =
      c * (S (n + 2) - 2 * S (n + 1) + S n) + (S n * S (n + 2) - S (n + 1) ^ 2) := by ring
  rw [scalarShanks, scalarShanks, hden', hnum, add_div, mul_div_cancel_right₀ c hden]

/-- Right-scaling equivariance of the scalar Shanks transformation. -/
theorem scalarShanks_mul_const (S : ℕ → 𝕜) (c : 𝕜) (n : ℕ) :
    scalarShanks (fun k ↦ S k * c) n = scalarShanks S n * c := by
  by_cases hc : c = 0
  · simp [scalarShanks, hc]
  · have hnum : S n * c * (S (n + 2) * c) - (S (n + 1) * c) ^ 2 =
        (S n * S (n + 2) - S (n + 1) ^ 2) * c * c := by ring
    have hden : S (n + 2) * c - 2 * (S (n + 1) * c) + S n * c =
        (S (n + 2) - 2 * S (n + 1) + S n) * c := by ring
    rw [scalarShanks, scalarShanks, hnum, hden, mul_div_mul_right _ _ hc, mul_div_right_comm]

/-- Left-scaling equivariance of the scalar Shanks transformation. -/
theorem scalarShanks_const_mul (c : 𝕜) (S : ℕ → 𝕜) (n : ℕ) :
    scalarShanks (fun k ↦ c * S k) n = c * scalarShanks S n := by
  simpa [mul_comm c] using scalarShanks_mul_const S c n

/-- Aitken delta-squared representation of the scalar Shanks transformation. -/
theorem scalarShanks_eq_sub_sq_div (S : ℕ → 𝕜) (n : ℕ)
    (hden : S (n + 2) - 2 * S (n + 1) + S n ≠ 0) :
    scalarShanks S n = S n - fwdDiff S n ^ 2 / (S (n + 2) - 2 * S (n + 1) + S n) := by
  have hnum : S n * S (n + 2) - S (n + 1) ^ 2 =
      S n * (S (n + 2) - 2 * S (n + 1) + S n) - (S (n + 1) - S n) ^ 2 := by ring
  rw [scalarShanks, fwdDiff, hnum, sub_div, mul_div_cancel_right₀ _ hden]

/-- Forward difference of a single-transient scalar sequence `sLim + α * ρ ^ k`. -/
theorem fwdDiff_singleTransient (sLim α ρ : 𝕜) (n : ℕ) :
    fwdDiff (fun k ↦ sLim + α * ρ ^ k) n = α * (ρ ^ (n + 1) - ρ ^ n) := by
  simp only [fwdDiff]; ring

/-- Non-vanishing of the forward difference of `sLim + α * ρ ^ k` for `α ≠ 0`, `ρ ≠ 0`, `ρ ≠ 1`. -/
theorem fwdDiff_singleTransient_ne_zero {sLim α ρ : 𝕜} (hα : α ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (n : ℕ) : fwdDiff (fun k ↦ sLim + α * ρ ^ k) n ≠ 0 := by
  have hfac : α * (ρ ^ (n + 1) - ρ ^ n) = α * ρ ^ n * (ρ - 1) := by ring
  rw [fwdDiff_singleTransient, hfac]
  exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero n hρ0)) (sub_ne_zero.mpr hρ1)

private theorem secondDiff_singleTransient (sLim α ρ : 𝕜) (n : ℕ) :
    (sLim + α * ρ ^ (n + 2)) - 2 * (sLim + α * ρ ^ (n + 1)) + (sLim + α * ρ ^ n) =
      α * ρ ^ n * (ρ - 1) ^ 2 := by ring

/-- Non-vanishing of the Shanks denominator on `sLim + α * ρ ^ k` for `α ≠ 0`, `ρ ≠ 0`, `ρ ≠ 1`. -/
theorem secondDiff_singleTransient_ne_zero {sLim α ρ : 𝕜} (hα : α ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (n : ℕ) :
    (sLim + α * ρ ^ (n + 2)) - 2 * (sLim + α * ρ ^ (n + 1)) + (sLim + α * ρ ^ n) ≠ 0 := by
  rw [secondDiff_singleTransient]
  exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero n hρ0)) (pow_ne_zero 2 (sub_ne_zero.mpr hρ1))

/-- Exact transient-ratio recovery for `sLim + α * ρ ^ k`. -/
theorem scalarShanksRatio_singleTransient {sLim α ρ : 𝕜} (hα : α ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (n : ℕ) : scalarShanksRatio (fun k ↦ sLim + α * ρ ^ k) n = ρ := by
  have hden := fwdDiff_singleTransient_ne_zero (sLim := sLim) hα hρ0 hρ1 n
  have hrel : fwdDiff (fun k ↦ sLim + α * ρ ^ k) (n + 1) =
      ρ * fwdDiff (fun k ↦ sLim + α * ρ ^ k) n := by simp only [fwdDiff_singleTransient]; ring
  rw [scalarShanksRatio, hrel, mul_div_cancel_right₀ ρ hden]

/-- Exact transient-amplitude recovery for `sLim + α * ρ ^ k`. -/
theorem scalarShanksAmp_singleTransient (sLim α : 𝕜) {ρ : 𝕜} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (n : ℕ) :
    scalarShanksAmp (fun k ↦ sLim + α * ρ ^ k) ρ n = α := by
  have hden : ρ ^ (n + 1) - ρ ^ n ≠ 0 := by
    rw [show ρ ^ (n + 1) - ρ ^ n = ρ ^ n * (ρ - 1) by ring]
    exact mul_ne_zero (pow_ne_zero n hρ0) (sub_ne_zero.mpr hρ1)
  rw [scalarShanksAmp, fwdDiff_singleTransient, mul_div_cancel_right₀ α hden]

/-- Exact limit recovery by the scalar Shanks transformation on `sLim + α * ρ ^ k`. -/
theorem scalarShanks_singleTransient {sLim α ρ : 𝕜} (hα : α ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (n : ℕ) : scalarShanks (fun k ↦ sLim + α * ρ ^ k) n = sLim := by
  have hden := secondDiff_singleTransient_ne_zero (sLim := sLim) hα hρ0 hρ1 n
  have hnum : (sLim + α * ρ ^ n) * (sLim + α * ρ ^ (n + 2)) - (sLim + α * ρ ^ (n + 1)) ^ 2 =
      sLim * ((sLim + α * ρ ^ (n + 2)) - 2 * (sLim + α * ρ ^ (n + 1)) + (sLim + α * ρ ^ n)) := by
    ring
  rw [scalarShanks, hnum, mul_div_cancel_right₀ sLim hden]

end ScalarShanks

/-! ### Asymptotic scalar Shanks recovery for a diverging transient on a convergent background -/

section ScalarShanksAsymptotics

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem rho_ne_zero_of_one_lt_norm {ρ : 𝕜} (hρ : 1 < ‖ρ‖) : ρ ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hρ; linarith

private theorem rho_ne_one_of_one_lt_norm {ρ : 𝕜} (hρ : 1 < ‖ρ‖) : ρ ≠ 1 := by
  intro h1; rw [h1, norm_one] at hρ; exact lt_irrefl 1 hρ

private theorem tendsto_inv_pow_zero_of_one_lt_norm {ρ : 𝕜} (hρ : 1 < ‖ρ‖) :
    Tendsto (fun n : ℕ ↦ (ρ⁻¹) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hρ)

private theorem tendsto_rescaled_fwdDiff_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hρ : 1 < ‖ρ‖) :
    Tendsto (fun n ↦ (ρ⁻¹) ^ n * fwdDiff (fun k ↦ C k + α * ρ ^ k) n)
      atTop (𝓝 (α * (ρ - 1))) := by
  have hρ0 : ρ ≠ 0 := rho_ne_zero_of_one_lt_norm hρ
  have hterm := ((tendsto_inv_pow_zero_of_one_lt_norm hρ).mul
    (tendsto_fwdDiff_zero_of_tendsto hC)).add_const (α * (ρ - 1))
  rw [zero_mul, zero_add] at hterm
  refine hterm.congr fun n ↦ ?_
  have hpow : (ρ⁻¹) ^ n * ρ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hρ0, one_pow]
  calc
    (ρ⁻¹) ^ n * fwdDiff C n + α * (ρ - 1)
        = (ρ⁻¹) ^ n * fwdDiff C n + (ρ⁻¹) ^ n * ρ ^ n * (α * (ρ - 1)) := by rw [hpow, one_mul]
    _ = (ρ⁻¹) ^ n * fwdDiff (fun k ↦ C k + α * ρ ^ k) n := by simp only [fwdDiff]; ring

private theorem tendsto_rescaled_secondDiff_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hρ : 1 < ‖ρ‖) :
    Tendsto (fun n ↦ (ρ⁻¹) ^ n *
      ((C (n + 2) + α * ρ ^ (n + 2)) - 2 * (C (n + 1) + α * ρ ^ (n + 1)) +
        (C n + α * ρ ^ n))) atTop (𝓝 (α * (ρ - 1) ^ 2)) := by
  have hρ0 : ρ ≠ 0 := rho_ne_zero_of_one_lt_norm hρ
  have hC1 : Tendsto (fun n ↦ C (n + 1)) atTop (𝓝 sLim) := hC.comp (tendsto_add_atTop_nat 1)
  have hC2 : Tendsto (fun n ↦ C (n + 2)) atTop (𝓝 sLim) := hC.comp (tendsto_add_atTop_nat 2)
  have hd2C : Tendsto (fun n ↦ C (n + 2) - 2 * C (n + 1) + C n) atTop (𝓝 0) := by
    have h := (hC2.sub (hC1.const_mul 2)).add hC
    rwa [show sLim - 2 * sLim + sLim = 0 by ring] at h
  have hterm := ((tendsto_inv_pow_zero_of_one_lt_norm hρ).mul hd2C).add_const (α * (ρ - 1) ^ 2)
  rw [zero_mul, zero_add] at hterm
  refine hterm.congr fun n ↦ ?_
  have hpow : (ρ⁻¹) ^ n * ρ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hρ0, one_pow]
  calc
    (ρ⁻¹) ^ n * (C (n + 2) - 2 * C (n + 1) + C n) + α * (ρ - 1) ^ 2
        = (ρ⁻¹) ^ n * (C (n + 2) - 2 * C (n + 1) + C n) +
            (ρ⁻¹) ^ n * ρ ^ n * (α * (ρ - 1) ^ 2) := by rw [hpow, one_mul]
    _ = (ρ⁻¹) ^ n * ((C (n + 2) + α * ρ ^ (n + 2)) -
          2 * (C (n + 1) + α * ρ ^ (n + 1)) + (C n + α * ρ ^ n)) := by ring

/-- Eventually non-vanishing forward differences for a convergent sequence `C` perturbed by a
divergent geometric transient `α * ρ ^ n` (`α ≠ 0`, `1 < ‖ρ‖`). -/
theorem eventually_fwdDiff_ne_zero_of_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hα : α ≠ 0) (hρ : 1 < ‖ρ‖) :
    ∀ᶠ n in atTop, fwdDiff (fun k ↦ C k + α * ρ ^ k) n ≠ 0 := by
  have hlim_ne : α * (ρ - 1) ≠ 0 :=
    mul_ne_zero hα (sub_ne_zero.mpr (rho_ne_one_of_one_lt_norm hρ))
  exact ((tendsto_rescaled_fwdDiff_divergentTransient hC hρ).eventually_ne hlim_ne).mono
    fun _ hn hzero ↦ hn (by simp [hzero])

/-- Eventually non-vanishing Shanks denominator for `S n = C n + α * ρ ^ n` with `C n → sLim`,
`α ≠ 0`, and `1 < ‖ρ‖`. -/
theorem eventually_secondDiff_ne_zero_of_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hα : α ≠ 0) (hρ : 1 < ‖ρ‖) :
    ∀ᶠ n in atTop,
      (C (n + 2) + α * ρ ^ (n + 2)) - 2 * (C (n + 1) + α * ρ ^ (n + 1)) +
        (C n + α * ρ ^ n) ≠ 0 := by
  have hlim_ne : α * (ρ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero hα (pow_ne_zero 2 (sub_ne_zero.mpr (rho_ne_one_of_one_lt_norm hρ)))
  exact ((tendsto_rescaled_secondDiff_divergentTransient hC hρ).eventually_ne hlim_ne).mono
    fun _ hn hzero ↦ hn (by simp [hzero])

/-- Asymptotic recovery of the transient ratio `ρ` by `scalarShanksRatio` when `C n → sLim`,
`α ≠ 0`, and `1 < ‖ρ‖`. -/
theorem tendsto_scalarShanksRatio_of_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hα : α ≠ 0) (hρ : 1 < ‖ρ‖) :
    Tendsto (scalarShanksRatio (fun k ↦ C k + α * ρ ^ k)) atTop (𝓝 ρ) := by
  set S : ℕ → 𝕜 := fun k ↦ C k + α * ρ ^ k
  have hρ0 : ρ ≠ 0 := rho_ne_zero_of_one_lt_norm hρ
  have hlim_ne : α * (ρ - 1) ≠ 0 :=
    mul_ne_zero hα (sub_ne_zero.mpr (rho_ne_one_of_one_lt_norm hρ))
  have hden := tendsto_rescaled_fwdDiff_divergentTransient (α := α) hC hρ
  have hnum := (hden.comp (tendsto_add_atTop_nat 1)).const_mul ρ
  have hquot := hnum.div hden hlim_ne
  rw [mul_div_cancel_right₀ ρ hlim_ne] at hquot
  refine hquot.congr fun n ↦ ?_
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hinv_ne : (ρ⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hρ0)
  have hmul : ρ * ((ρ⁻¹) ^ (n + 1) * fwdDiff S (n + 1)) = (ρ⁻¹) ^ n * fwdDiff S (n + 1) := by
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ0, one_mul]
  rw [hmul, scalarShanksRatio, mul_div_mul_left _ _ hinv_ne]

/-- Asymptotic recovery of the transient amplitude `α` by `scalarShanksAmp` when `C n → sLim` and
`1 < ‖ρ‖`. -/
theorem tendsto_scalarShanksAmp_of_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hρ : 1 < ‖ρ‖) :
    Tendsto (scalarShanksAmp (fun k ↦ C k + α * ρ ^ k) ρ) atTop (𝓝 α) := by
  have hρ0 : ρ ≠ 0 := rho_ne_zero_of_one_lt_norm hρ
  have hρ1_sub : ρ - 1 ≠ 0 := sub_ne_zero.mpr (rho_ne_one_of_one_lt_norm hρ)
  have hquot := (tendsto_rescaled_fwdDiff_divergentTransient (α := α) hC hρ).div_const (ρ - 1)
  rw [mul_div_cancel_right₀ α hρ1_sub] at hquot
  refine hquot.congr fun n ↦ ?_
  have hpow : (ρ⁻¹) ^ n * ρ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hρ0, one_pow]
  have hinv_ne : (ρ⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hρ0)
  have hden : (ρ⁻¹) ^ n * (ρ ^ (n + 1) - ρ ^ n) = ρ - 1 := by
    calc
      (ρ⁻¹) ^ n * (ρ ^ (n + 1) - ρ ^ n) = (ρ⁻¹) ^ n * ρ ^ n * (ρ - 1) := by ring
      _ = ρ - 1 := by rw [hpow, one_mul]
  rw [scalarShanksAmp, ← hden, mul_div_mul_left _ _ hinv_ne]

/-- Divergence in norm of `S n = C n + α * ρ ^ n` when `C n → sLim`, `α ≠ 0`, and `1 < ‖ρ‖`. -/
theorem tendsto_norm_atTop_of_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hα : α ≠ 0) (hρ : 1 < ‖ρ‖) :
    Tendsto (fun n ↦ ‖C n + α * ρ ^ n‖) atTop atTop := by
  have hmain : Tendsto (fun n : ℕ ↦ ‖α * ρ ^ n‖) atTop atTop := by
    simpa [norm_mul, norm_pow] using
      Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hα) (tendsto_pow_atTop_atTop_of_one_lt hρ)
  rw [Filter.tendsto_atTop] at hmain ⊢
  intro b
  have hM : ∀ᶠ n in atTop, ‖C n‖ ≤ ‖sLim‖ + 1 :=
    ((tendsto_order.mp hC.norm).2 (‖sLim‖ + 1) (by linarith)).mono fun _ hn ↦ le_of_lt hn
  filter_upwards [hmain (b + (‖sLim‖ + 1)), hM] with n hn hCn
  have htri := norm_sub_norm_le (α * ρ ^ n) (-C n)
  rw [sub_neg_eq_add, norm_neg, add_comm] at htri
  linarith

/-- Asymptotic convergence of `scalarShanks S` to `sLim` for `S n = C n + α * ρ ^ n` with
`C n → sLim`, `α ≠ 0`, and `1 < ‖ρ‖`, even though `‖S n‖ → ∞`. -/
theorem tendsto_scalarShanks_of_divergentTransient {C : ℕ → 𝕜} {sLim α ρ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hα : α ≠ 0) (hρ : 1 < ‖ρ‖) :
    Tendsto (scalarShanks (fun k ↦ C k + α * ρ ^ k)) atTop (𝓝 sLim) := by
  set S : ℕ → 𝕜 := fun k ↦ C k + α * ρ ^ k
  have hρ0 : ρ ≠ 0 := rho_ne_zero_of_one_lt_norm hρ
  have hinv := tendsto_inv_pow_zero_of_one_lt_norm hρ
  have hC1 : Tendsto (fun n ↦ C (n + 1)) atTop (𝓝 sLim) := hC.comp (tendsto_add_atTop_nat 1)
  have hC2 : Tendsto (fun n ↦ C (n + 2)) atTop (𝓝 sLim) := hC.comp (tendsto_add_atTop_nat 2)
  have hquadC : Tendsto (fun n ↦ C n * C (n + 2) - C (n + 1) ^ 2) atTop (𝓝 0) := by
    have h := (hC.mul hC2).sub (hC1.pow 2)
    rwa [show sLim * sLim - sLim ^ 2 = 0 by ring] at h
  have hlinC : Tendsto (fun n ↦ C n * ρ ^ 2 - 2 * C (n + 1) * ρ + C (n + 2))
      atTop (𝓝 (sLim * (ρ - 1) ^ 2)) := by
    have h := ((hC.mul_const (ρ ^ 2)).sub ((hC1.const_mul 2).mul_const ρ)).add hC2
    rwa [show sLim * ρ ^ 2 - 2 * sLim * ρ + sLim = sLim * (ρ - 1) ^ 2 by ring] at h
  have hnum : Tendsto (fun n ↦ (ρ⁻¹) ^ n * (S n * S (n + 2) - S (n + 1) ^ 2))
      atTop (𝓝 (sLim * (α * (ρ - 1) ^ 2))) := by
    have hterm := (hinv.mul hquadC).add (hlinC.const_mul α)
    rw [show (0 : 𝕜) * 0 + α * (sLim * (ρ - 1) ^ 2) = sLim * (α * (ρ - 1) ^ 2) by ring] at hterm
    refine hterm.congr fun n ↦ ?_
    have hpow : (ρ⁻¹) ^ n * ρ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hρ0, one_pow]
    calc
      (ρ⁻¹) ^ n * (C n * C (n + 2) - C (n + 1) ^ 2) +
          α * (C n * ρ ^ 2 - 2 * C (n + 1) * ρ + C (n + 2))
          = (ρ⁻¹) ^ n * (C n * C (n + 2) - C (n + 1) ^ 2) +
              (ρ⁻¹) ^ n * ρ ^ n * (α * (C n * ρ ^ 2 - 2 * C (n + 1) * ρ + C (n + 2))) := by
            rw [hpow, one_mul]
      _ = (ρ⁻¹) ^ n * (S n * S (n + 2) - S (n + 1) ^ 2) := by simp only [S]; ring
  have hden := tendsto_rescaled_secondDiff_divergentTransient (α := α) hC hρ
  have hden_ne : α * (ρ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero hα (pow_ne_zero 2 (sub_ne_zero.mpr (rho_ne_one_of_one_lt_norm hρ)))
  have hquot := hnum.div hden hden_ne
  rw [mul_div_cancel_right₀ sLim hden_ne] at hquot
  refine hquot.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  have hinv_ne : (ρ⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hρ0)
  rw [scalarShanks, mul_div_mul_left _ _ hinv_ne]

end ScalarShanksAsymptotics

/-! ### Pointwise surface Shanks transformation and localized zero-denominator phenomenon -/

section PointwiseScalarShanks

/-- Pointwise scalar Shanks transformation applied independently at each spatial point `x : X`. -/
def pointwiseScalarShanks {𝕜 X : Type*} [Field 𝕜] (S : ℕ → X → 𝕜) (n : ℕ) (x : X) : 𝕜 :=
  scalarShanks (fun k ↦ S k x) n

theorem pointwiseScalarShanks_def {𝕜 X : Type*} [Field 𝕜] (S : ℕ → X → 𝕜) (n : ℕ) (x : X) :
    pointwiseScalarShanks S n x = scalarShanks (fun k ↦ S k x) n := rfl

/-- Concrete two-mode spatial sequence `(2 : ℝ) ^ k + x * (3 : ℝ) ^ k` illustrating how pointwise
scalar Shanks encounters localized zero denominators on multi-mode fields. -/
def twoModeSurfaceSeq (k : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ k + x * (3 : ℝ) ^ k

theorem twoModeSurfaceSeq_def (k : ℕ) (x : ℝ) :
    twoModeSurfaceSeq k x = (2 : ℝ) ^ k + x * (3 : ℝ) ^ k := rfl

/-- Second forward difference of `twoModeSurfaceSeq` at step `n` and point `x`. -/
theorem twoModeSurfaceSeq_secondDiff (n : ℕ) (x : ℝ) :
    twoModeSurfaceSeq (n + 2) x - 2 * twoModeSurfaceSeq (n + 1) x + twoModeSurfaceSeq n x =
      (2 : ℝ) ^ n + 4 * x * (3 : ℝ) ^ n := by
  simp only [twoModeSurfaceSeq]; ring

/-- At every iteration `n`, there exists a unique spatial location `x = -(2 / 3) ^ n / 4` where
the pointwise scalar Shanks denominator vanishes even though the temporal sequence at `x` has
nonzero forward differences (hence is non-constant). -/
theorem exists_localized_zero_denom_twoModeSurfaceSeq (n : ℕ) :
    ∃ x : ℝ,
      (twoModeSurfaceSeq (n + 2) x - 2 * twoModeSurfaceSeq (n + 1) x + twoModeSurfaceSeq n x = 0) ∧
      fwdDiff (fun k ↦ twoModeSurfaceSeq k x) n ≠ 0 ∧
      (∀ c : ℝ, (fun k ↦ twoModeSurfaceSeq k x) ≠ fun _ ↦ c) ∧
      ∀ y : ℝ, y ≠ x →
        twoModeSurfaceSeq (n + 2) y - 2 * twoModeSurfaceSeq (n + 1) y +
          twoModeSurfaceSeq n y ≠ 0 := by
  let x₀ : ℝ := -((2 : ℝ) / 3) ^ n / 4
  have h3 : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfd_val : fwdDiff (fun k ↦ twoModeSurfaceSeq k x₀) n = (2 : ℝ) ^ n / 2 := by
    simp only [fwdDiff, twoModeSurfaceSeq, x₀, div_pow]
    field_simp [h3]; ring
  have hfd_ne : fwdDiff (fun k ↦ twoModeSurfaceSeq k x₀) n ≠ 0 := by rw [hfd_val]; positivity
  refine ⟨x₀, ?_, hfd_ne, ?_, ?_⟩
  · rw [twoModeSurfaceSeq_secondDiff]
    simp only [x₀, div_pow]
    field_simp [h3]; ring
  · intro c hc
    have hdiff := congr_arg (fun f ↦ fwdDiff f n) hc
    rw [fwdDiff_const] at hdiff
    exact hfd_ne hdiff
  · intro y hy hzero
    apply hy
    rw [twoModeSurfaceSeq_secondDiff] at hzero
    have h43 : (4 : ℝ) * (3 : ℝ) ^ n ≠ 0 := mul_ne_zero (by norm_num) h3
    apply mul_right_cancel₀ h43
    have hlhs : y * (4 * (3 : ℝ) ^ n) = -((2 : ℝ) ^ n) := by linarith
    have hrhs : x₀ * (4 * (3 : ℝ) ^ n) = -((2 : ℝ) ^ n) := by
      simp only [x₀, div_pow]; field_simp [h3]
    exact hlhs.trans hrhs.symm

end PointwiseScalarShanks

/-! ### Vector Shanks transformation and iterated higher-order $\mathcal{G}^m$ -/

section VectorShanks

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Vector Shanks Rayleigh ratio `⟪ΔS_n, ΔS_{n+1}⟫_𝕜 / ‖ΔS_n‖^2`.

Because Mathlib's `inner 𝕜 a b` is conjugate-linear in `a` and linear in `b`, placing
`fwdDiff S n` in the first slot and `fwdDiff S (n + 1)` in the second slot matches the paper's
convention `<ΔS_{n+1}, ΔS_n> / ‖ΔS_n‖^2` where `<·, ·>` is linear in the first argument. -/
noncomputable def vectorShanksRatio (S : ℕ → E) (n : ℕ) : 𝕜 :=
  inner 𝕜 (fwdDiff S n) (fwdDiff S (n + 1)) / ((‖fwdDiff S n‖ : 𝕜) ^ 2)

theorem vectorShanksRatio_def (S : ℕ → E) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) S n =
      inner 𝕜 (fwdDiff S n) (fwdDiff S (n + 1)) / ((‖fwdDiff S n‖ : 𝕜) ^ 2) := rfl

/-- Vector Shanks mode amplitude estimator `(μ ^ (n + 1) - μ ^ n)⁻¹ • ΔS_n`. -/
noncomputable def vectorShanksMode (S : ℕ → E) (μ : 𝕜) (n : ℕ) : E :=
  (μ ^ (n + 1) - μ ^ n)⁻¹ • fwdDiff S n

theorem vectorShanksMode_def (S : ℕ → E) (μ : 𝕜) (n : ℕ) :
    vectorShanksMode S μ n = (μ ^ (n + 1) - μ ^ n)⁻¹ • fwdDiff S n := rfl

/-- First-order vector Shanks transformation
`G_n = (λ_n - 1)⁻¹ • (λ_n • S_n - S_{n+1})` with `λ_n = vectorShanksRatio S n`. -/
noncomputable def vectorShanks (S : ℕ → E) (n : ℕ) : E :=
  (vectorShanksRatio (𝕜 := 𝕜) S n - 1)⁻¹ •
    (vectorShanksRatio (𝕜 := 𝕜) S n • S n - S (n + 1))

theorem vectorShanks_def (S : ℕ → E) (n : ℕ) :
    vectorShanks (𝕜 := 𝕜) S n =
      (vectorShanksRatio (𝕜 := 𝕜) S n - 1)⁻¹ •
        (vectorShanksRatio (𝕜 := 𝕜) S n • S n - S (n + 1)) := rfl

/-- Iterated `m`-th order vector Shanks transformation $\mathcal{G}^m$. -/
noncomputable def iteratedVectorShanks (m : ℕ) (S : ℕ → E) : ℕ → E :=
  (vectorShanks (𝕜 := 𝕜) (E := E))^[m] S

theorem iteratedVectorShanks_def (m : ℕ) (S : ℕ → E) :
    iteratedVectorShanks (𝕜 := 𝕜) m S = (vectorShanks (𝕜 := 𝕜) (E := E))^[m] S := rfl

@[simp, grind =]
theorem iteratedVectorShanks_zero (S : ℕ → E) :
    iteratedVectorShanks (𝕜 := 𝕜) 0 S = S := rfl

@[simp, grind =]
theorem iteratedVectorShanks_one (S : ℕ → E) :
    iteratedVectorShanks (𝕜 := 𝕜) 1 S = vectorShanks (𝕜 := 𝕜) S := rfl

theorem iteratedVectorShanks_two (S : ℕ → E) :
    iteratedVectorShanks (𝕜 := 𝕜) 2 S =
      vectorShanks (𝕜 := 𝕜) (vectorShanks (𝕜 := 𝕜) S) := rfl

theorem iteratedVectorShanks_succ_apply (m : ℕ) (S : ℕ → E) (n : ℕ) :
    iteratedVectorShanks (𝕜 := 𝕜) (m + 1) S n =
      vectorShanks (𝕜 := 𝕜) (iteratedVectorShanks (𝕜 := 𝕜) m S) n := by
  rw [iteratedVectorShanks, Function.iterate_succ_apply', iteratedVectorShanks]

theorem iteratedVectorShanks_succ_apply' (m : ℕ) (S : ℕ → E) (n : ℕ) :
    iteratedVectorShanks (𝕜 := 𝕜) (m + 1) S n =
      iteratedVectorShanks (𝕜 := 𝕜) m (vectorShanks (𝕜 := 𝕜) S) n := by
  rw [iteratedVectorShanks, Function.iterate_succ_apply, iteratedVectorShanks]

@[simp]
theorem vectorShanksRatio_const_add (c : E) (S : ℕ → E) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ c + S k) n = vectorShanksRatio (𝕜 := 𝕜) S n := by
  simp [vectorShanksRatio]

@[simp]
theorem vectorShanksMode_const_add (c : E) (S : ℕ → E) (μ : 𝕜) (n : ℕ) :
    vectorShanksMode (fun k ↦ c + S k) μ n = vectorShanksMode S μ n := by
  simp [vectorShanksMode]

/-- Translation equivariance of `vectorShanks` when `vectorShanksRatio S n ≠ 1`. -/
theorem vectorShanks_const_add (c : E) (S : ℕ → E) (n : ℕ)
    (hr : vectorShanksRatio (𝕜 := 𝕜) S n ≠ 1) :
    vectorShanks (𝕜 := 𝕜) (fun k ↦ c + S k) n = c + vectorShanks (𝕜 := 𝕜) S n := by
  set r := vectorShanksRatio (𝕜 := 𝕜) S n
  have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hlin : r • (c + S n) - (c + S (n + 1)) = (r - 1) • c + (r • S n - S (n + 1)) := by
    rw [smul_add, sub_smul, one_smul]; abel
  rw [vectorShanks, vectorShanksRatio_const_add, hlin, smul_add, inv_smul_smul₀ hr_sub,
    vectorShanks]

/-- Scale invariance of `vectorShanksRatio` under nonzero scalar multiplication. -/
theorem vectorShanksRatio_smul {α : 𝕜} (hα : α ≠ 0) (S : ℕ → E) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ α • S k) n = vectorShanksRatio (𝕜 := 𝕜) S n := by
  have hnorm_ne : ((‖α‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))
  rw [vectorShanksRatio, fwdDiff_smul, fwdDiff_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, RCLike.conj_mul, norm_smul, RCLike.ofReal_mul, mul_pow,
    mul_div_mul_left _ _ hnorm_ne, vectorShanksRatio]

/-- Scaling equivariance of `vectorShanks` under scalar multiplication. -/
theorem vectorShanks_smul (α : 𝕜) (S : ℕ → E) (n : ℕ) :
    vectorShanks (𝕜 := 𝕜) (fun k ↦ α • S k) n = α • vectorShanks (𝕜 := 𝕜) S n := by
  by_cases hα : α = 0
  · simp [vectorShanks, hα]
  · rw [vectorShanks, vectorShanksRatio_smul hα]
    set r := vectorShanksRatio (𝕜 := 𝕜) S n
    rw [show r • α • S n - α • S (n + 1) = α • (r • S n - S (n + 1)) by
      rw [smul_comm r α, smul_sub], smul_comm (r - 1)⁻¹ α, vectorShanks]

/-- Three-point stencil locality of `vectorShanks`: `vectorShanks S k` depends only on
`S k`, `S (k + 1)`, and `S (k + 2)`. -/
theorem vectorShanks_congr_stencil {S₁ S₂ : ℕ → E} {k : ℕ}
    (h : ∀ j ≤ 2, S₁ (k + j) = S₂ (k + j)) :
    vectorShanks (𝕜 := 𝕜) S₁ k = vectorShanks (𝕜 := 𝕜) S₂ k := by
  have h0 : S₁ k = S₂ k := by simpa using h 0 (by omega)
  have h1 : S₁ (k + 1) = S₂ (k + 1) := h 1 (by omega)
  have h2 : S₁ (k + 2) = S₂ (k + 2) := h 2 (by omega)
  have hd0 : fwdDiff S₁ k = fwdDiff S₂ k := by rw [fwdDiff, fwdDiff, h0, h1]
  have hd1 : fwdDiff S₁ (k + 1) = fwdDiff S₂ (k + 1) := by
    rw [fwdDiff, fwdDiff, Nat.add_assoc, h1, h2]
  have hr : vectorShanksRatio (𝕜 := 𝕜) S₁ k = vectorShanksRatio (𝕜 := 𝕜) S₂ k := by
    rw [vectorShanksRatio, vectorShanksRatio, hd0, hd1]
  rw [vectorShanks, vectorShanks, hr, h0, h1]

/-- Exact `2 * m + 1` stencil locality of `iteratedVectorShanks m`: the `k`-th term of the `m`-th
iterated vector Shanks transform depends only on `S (k + j)` for `0 ≤ j ≤ 2 * m` (in particular,
the initial term at `k = 0` uses the `2 * m + 1` terms `S 0, ..., S (2 * m)`). -/
theorem iteratedVectorShanks_congr_stencil (m : ℕ) {S₁ S₂ : ℕ → E} {k : ℕ}
    (h : ∀ j ≤ 2 * m, S₁ (k + j) = S₂ (k + j)) :
    iteratedVectorShanks (𝕜 := 𝕜) m S₁ k = iteratedVectorShanks (𝕜 := 𝕜) m S₂ k := by
  induction m generalizing k with
  | zero => simpa using h 0 (by omega)
  | succ m ih =>
    rw [iteratedVectorShanks_succ_apply, iteratedVectorShanks_succ_apply]
    refine vectorShanks_congr_stencil fun r hr ↦ ih fun j hj ↦ ?_
    rw [Nat.add_assoc]
    exact h (r + j) (by omega)

/-- Eventual congruence of `vectorShanks` under `Filter.EventuallyEq`. -/
theorem EventuallyEq.vectorShanks {S₁ S₂ : ℕ → E} (h : S₁ =ᶠ[atTop] S₂) :
    vectorShanks (𝕜 := 𝕜) S₁ =ᶠ[atTop] vectorShanks (𝕜 := 𝕜) S₂ := by
  rw [Filter.EventuallyEq, eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun k hk ↦ vectorShanks_congr_stencil fun j _ ↦ hN (k + j) (by omega)⟩

/-- Eventual congruence of `vectorShanksRatio` under `Filter.EventuallyEq`. -/
theorem EventuallyEq.vectorShanksRatio {S₁ S₂ : ℕ → E} (h : S₁ =ᶠ[atTop] S₂) :
    vectorShanksRatio (𝕜 := 𝕜) S₁ =ᶠ[atTop] vectorShanksRatio (𝕜 := 𝕜) S₂ := by
  rw [Filter.EventuallyEq, eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun k hk ↦ ?_⟩
  have hd0 : fwdDiff S₁ k = fwdDiff S₂ k := by
    rw [fwdDiff, fwdDiff, hN k hk, hN (k + 1) (by omega)]
  have hd1 : fwdDiff S₁ (k + 1) = fwdDiff S₂ (k + 1) := by
    rw [fwdDiff, fwdDiff, Nat.add_assoc, hN (k + 1) (by omega), hN (k + 2) (by omega)]
  rw [vectorShanksRatio_def, vectorShanksRatio_def, hd0, hd1]

/-- Eventual congruence of `vectorShanksMode` under `Filter.EventuallyEq`. -/
theorem EventuallyEq.vectorShanksMode {S₁ S₂ : ℕ → E} (h : S₁ =ᶠ[atTop] S₂) (μ : 𝕜) :
    vectorShanksMode S₁ μ =ᶠ[atTop] vectorShanksMode S₂ μ := by
  rw [Filter.EventuallyEq, eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [vectorShanksMode_def, vectorShanksMode_def, fwdDiff, fwdDiff, hN k hk, hN (k + 1) (by omega)]

/-! #### Single-mode exactness of vector Shanks -/

private theorem inner_smul_right_div_norm_sq {x : E} (hx : x ≠ 0) (μ : 𝕜) :
    inner 𝕜 x (μ • x) / ((‖x‖ : 𝕜) ^ 2) = μ := by
  have hnorm_ne : ((‖x‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_div_cancel_right₀ μ hnorm_ne]

/-- Forward difference of a single-mode vector sequence `sLim + μ ^ k • v`. -/
theorem fwdDiff_singleMode (sLim v : E) (μ : 𝕜) (n : ℕ) :
    fwdDiff (fun k ↦ sLim + μ ^ k • v) n = (μ ^ (n + 1) - μ ^ n) • v := by
  rw [fwdDiff_const_add, fwdDiff_geom_smul]

/-- Non-vanishing of `fwdDiff` on `sLim + μ ^ k • v` for `v ≠ 0`, `μ ≠ 0`, `μ ≠ 1`. -/
theorem fwdDiff_singleMode_ne_zero {sLim v : E} {μ : 𝕜}
    (hv : v ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    fwdDiff (fun k ↦ sLim + μ ^ k • v) n ≠ 0 := by
  rw [fwdDiff_singleMode, show μ ^ (n + 1) - μ ^ n = μ ^ n * (μ - 1) by ring]
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero n hμ0) (sub_ne_zero.mpr hμ1)) hv

/-- Collinearity `ΔS_{n+1} = μ • ΔS_n` for a single-mode vector sequence `sLim + μ ^ k • v`. -/
theorem fwdDiff_succ_singleMode (sLim v : E) (μ : 𝕜) (n : ℕ) :
    fwdDiff (fun k ↦ sLim + μ ^ k • v) (n + 1) =
      μ • fwdDiff (fun k ↦ sLim + μ ^ k • v) n := by
  rw [fwdDiff_singleMode, fwdDiff_singleMode, smul_smul]; congr 1; ring

/-- Exact eigenvalue recovery `vectorShanksRatio S n = μ` for `S k = sLim + μ ^ k • v`. -/
theorem vectorShanksRatio_singleMode {sLim v : E} {μ : 𝕜}
    (hv : v ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ sLim + μ ^ k • v) n = μ := by
  rw [vectorShanksRatio, fwdDiff_succ_singleMode]
  exact inner_smul_right_div_norm_sq (fwdDiff_singleMode_ne_zero hv hμ0 hμ1 n) μ

/-- Non-vanishing of `vectorShanksRatio S n - 1` on `S k = sLim + μ ^ k • v`. -/
theorem vectorShanksRatio_sub_one_singleMode_ne_zero {sLim v : E} {μ : 𝕜}
    (hv : v ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ sLim + μ ^ k • v) n - 1 ≠ 0 := by
  rw [vectorShanksRatio_singleMode hv hμ0 hμ1 n]; exact sub_ne_zero.mpr hμ1

/-- Exact mode-vector recovery `vectorShanksMode S μ n = v` for `S k = sLim + μ ^ k • v`. -/
theorem vectorShanksMode_singleMode (sLim v : E) {μ : 𝕜}
    (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanksMode (fun k ↦ sLim + μ ^ k • v) μ n = v := by
  have hfac : μ ^ (n + 1) - μ ^ n ≠ 0 := by
    rw [show μ ^ (n + 1) - μ ^ n = μ ^ n * (μ - 1) by ring]
    exact mul_ne_zero (pow_ne_zero n hμ0) (sub_ne_zero.mpr hμ1)
  rw [vectorShanksMode, fwdDiff_singleMode, inv_smul_smul₀ hfac]

/-- Exact limit recovery `vectorShanks S n = sLim` for `S k = sLim + μ ^ k • v`. -/
theorem vectorShanks_singleMode {sLim v : E} {μ : 𝕜}
    (hv : v ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanks (𝕜 := 𝕜) (fun k ↦ sLim + μ ^ k • v) n = sLim := by
  rw [vectorShanks, vectorShanksRatio_singleMode hv hμ0 hμ1 n]
  have hsub : μ • (sLim + μ ^ n • v) - (sLim + μ ^ (n + 1) • v) = (μ - 1) • sLim := by
    rw [smul_add, smul_smul, ← pow_succ', sub_smul, one_smul]; abel
  rw [hsub, inv_smul_smul₀ (sub_ne_zero.mpr hμ1)]

/-! #### Coincidence of vector Shanks and scalar Shanks in one dimension -/

/-- Over `E = 𝕜`, `vectorShanksRatio` coincides with `scalarShanksRatio`. -/
theorem vectorShanksRatio_eq_scalarShanksRatio (S : ℕ → 𝕜) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) S n = scalarShanksRatio S n := by
  by_cases hd : fwdDiff S n = 0
  · simp [vectorShanksRatio, scalarShanksRatio, hd]
  · have hstar : starRingEnd 𝕜 (fwdDiff S n) ≠ 0 := (map_ne_zero (starRingEnd 𝕜)).mpr hd
    rw [vectorShanksRatio, RCLike.inner_apply, mul_comm (fwdDiff S (n + 1)),
      ← RCLike.conj_mul (fwdDiff S n), mul_div_mul_left _ _ hstar, scalarShanksRatio]

/-- Over `E = 𝕜`, `vectorShanksMode` coincides with `scalarShanksAmp`. -/
theorem vectorShanksMode_eq_scalarShanksAmp (S : ℕ → 𝕜) (μ : 𝕜) (n : ℕ) :
    vectorShanksMode S μ n = scalarShanksAmp S μ n := by
  rw [vectorShanksMode, scalarShanksAmp, smul_eq_mul, div_eq_inv_mul]

/-- Over `E = 𝕜`, `vectorShanks` coincides with `scalarShanks` whenever `fwdDiff S n ≠ 0`. -/
theorem vectorShanks_eq_scalarShanks (S : ℕ → 𝕜) (n : ℕ) (hd : fwdDiff S n ≠ 0) :
    vectorShanks (𝕜 := 𝕜) S n = scalarShanks S n := by
  rw [vectorShanks, vectorShanksRatio_eq_scalarShanksRatio, scalarShanksRatio, scalarShanks]
  simp only [fwdDiff, smul_eq_mul]
  have hd' : S (n + 1) - S n ≠ 0 := hd
  by_cases hden : S (n + 2) - 2 * S (n + 1) + S n = 0
  · have hdiff : (S (n + 2) - S (n + 1)) / (S (n + 1) - S n) - 1 = 0 := by
      rw [div_sub_one hd', show S (n + 2) - S (n + 1) - (S (n + 1) - S n) =
        S (n + 2) - 2 * S (n + 1) + S n by ring, hden, zero_div]
    simp [hden, hdiff]
  · field_simp [hd', hden]; ring

/-! #### General rescaled asymptotic lemmas and single-dilating-mode recovery -/

/-- Cancellation of a nonzero common scalar factor `α` in the Rayleigh quotient
`⟪α • x, α • y⟫_𝕜 / ‖α • x‖ ^ 2`. -/
theorem vectorShanksRatio_scale_cancel {x y : E} {α : 𝕜} (hα : α ≠ 0) :
    inner 𝕜 (α • x) (α • y) / ((‖α • x‖ : 𝕜) ^ 2) =
      inner 𝕜 x y / ((‖x‖ : 𝕜) ^ 2) := by
  have hnorm_ne : ((‖α‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, norm_smul,
    RCLike.ofReal_mul, mul_pow, mul_div_mul_left _ _ hnorm_ne]

/-- Rescaled forward-difference, mode-estimator, and Rayleigh-ratio asymptotics for a vector
sequence eventually of the form `T k = sLim + μ ^ k • W k` with `W k → w ≠ 0`, `μ ≠ 0`, and
`μ ≠ 1`. -/
theorem tendsto_rescaled_mode_and_ratio {T W : ℕ → E} {sLim w : E} {μ : 𝕜}
    (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (hw : w ≠ 0)
    (hT : ∀ᶠ k in atTop, T k = sLim + μ ^ k • W k)
    (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun k ↦ (μ⁻¹) ^ k • fwdDiff T k) atTop (𝓝 ((μ - 1) • w)) ∧
      Tendsto (vectorShanksMode T μ) atTop (𝓝 w) ∧
      Tendsto (vectorShanksRatio (𝕜 := 𝕜) T) atTop (𝓝 μ) := by
  set Z : ℕ → E := fun k ↦ μ • W (k + 1) - W k
  set d : E := (μ - 1) • w
  have hd_ne : d ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hμ1) hw
  have hZ_lim : Tendsto Z atTop (𝓝 d) := by
    have h := ((hW.comp (tendsto_add_atTop_nat 1)).const_smul μ).sub hW
    rwa [show μ • w - w = d by dsimp only [d]; rw [sub_smul, one_smul]] at h
  have hfT : ∀ᶠ k in atTop, fwdDiff T k = μ ^ k • Z k := by
    filter_upwards [hT, (tendsto_add_atTop_nat 1).eventually hT] with k hk hk1
    rw [fwdDiff, hk1, hk]
    calc
      sLim + μ ^ (k + 1) • W (k + 1) - (sLim + μ ^ k • W k)
          = μ ^ (k + 1) • W (k + 1) - μ ^ k • W k := by abel
      _ = μ ^ k • Z k := by simp only [Z, pow_succ, mul_smul, smul_sub]
  have hres : Tendsto (fun k ↦ (μ⁻¹) ^ k • fwdDiff T k) atTop (𝓝 d) :=
    hZ_lim.congr' (hfT.mono fun k hk ↦ by
      dsimp only [Z]
      rw [hk, smul_smul, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_smul])
  have hmode : Tendsto (vectorShanksMode T μ) atTop (𝓝 w) := by
    have hsmul := hres.const_smul (μ - 1)⁻¹
    rw [inv_smul_smul₀ (sub_ne_zero.mpr hμ1)] at hsmul
    refine hsmul.congr fun k ↦ ?_
    rw [vectorShanksMode, smul_smul]; congr 1
    rw [show μ ^ (k + 1) - μ ^ k = μ ^ k * (μ - 1) by ring, mul_inv_rev, inv_pow, mul_comm]
  have hratio : Tendsto (vectorShanksRatio (𝕜 := 𝕜) T) atTop (𝓝 μ) := by
    have hZ1 : Tendsto (fun k ↦ μ • Z (k + 1)) atTop (𝓝 (μ • d)) :=
      (hZ_lim.comp (tendsto_add_atTop_nat 1)).const_smul μ
    have hnorm : Tendsto (fun k ↦ ((‖Z k‖ : 𝕜) ^ 2)) atTop (𝓝 ((‖d‖ : 𝕜) ^ 2)) :=
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto ‖d‖ |>.comp hZ_lim.norm).pow 2
    have hnorm_ne : ((‖d‖ : 𝕜) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd_ne))
    have hquot := (hZ_lim.inner hZ1).div hnorm hnorm_ne
    rw [inner_smul_right_div_norm_sq hd_ne μ] at hquot
    refine hquot.congr' ?_
    filter_upwards [hfT, (tendsto_add_atTop_nat 1).eventually hfT] with k hk hk1
    dsimp only [Pi.div_apply, Function.comp_apply]
    have hk1' : fwdDiff T (k + 1) = μ ^ k • (μ • Z (k + 1)) := by rw [hk1, pow_succ, mul_smul]
    rw [vectorShanksRatio, hk, hk1', vectorShanksRatio_scale_cancel (pow_ne_zero k hμ0)]
  exact ⟨hres, hmode, hratio⟩

/-- Asymptotic limit recovery `vectorShanks T → sLim` for a sequence eventually of the form
`T k = C k + μ ^ k • v` with `C k → sLim`, `v ≠ 0`, `μ ≠ 1`, and `1 ≤ ‖μ‖`. -/
theorem tendsto_vectorShanks_of_eventually_background {T C : ℕ → E} {sLim v : E} {μ : 𝕜}
    (hT : ∀ᶠ k in atTop, T k = C k + μ ^ k • v)
    (hC : Tendsto C atTop (𝓝 sLim)) (hv : v ≠ 0) (hμ1 : μ ≠ 1) (hμ_ge : 1 ≤ ‖μ‖) :
    Tendsto (vectorShanks (𝕜 := 𝕜) T) atTop (𝓝 sLim) := by
  have hμ0 : μ ≠ 0 := by intro h0; rw [h0, norm_zero] at hμ_ge; linarith
  have hinv_le : ∀ k : ℕ, ‖(μ⁻¹) ^ k‖ ≤ 1 := fun k ↦ by
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg μ)) (inv_le_one_of_one_le₀ hμ_ge)
  have hC_sub : Tendsto (fun k ↦ C k - sLim) atTop (𝓝 0) := by
    simpa [sub_self] using hC.sub_const sLim
  have hW_rem : Tendsto (fun k ↦ (μ⁻¹) ^ k • (C k - sLim)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hC_sub.norm)
    rw [sub_zero, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hinv_le k)
  let W : ℕ → E := fun k ↦ v + (μ⁻¹) ^ k • (C k - sLim)
  have hW : Tendsto W atTop (𝓝 v) := by simpa [W] using hW_rem.const_add v
  have hT' : ∀ᶠ k in atTop, T k = sLim + μ ^ k • W k := by
    filter_upwards [hT] with k hk
    rw [hk, smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hμ0, one_pow, one_smul]; abel
  obtain ⟨hZ, _, hratio⟩ := tendsto_rescaled_mode_and_ratio hμ0 hμ1 hv hT' hW
  set Z : ℕ → E := fun k ↦ (μ⁻¹) ^ k • fwdDiff T k
  set d : E := (μ - 1) • v
  have hd_ne : d ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hμ1) hv
  have hdC : Tendsto (fwdDiff C) atTop (𝓝 0) := tendsto_fwdDiff_zero_of_tendsto hC
  have hZ_eq : ∀ᶠ k in atTop, Z k = d + (μ⁻¹) ^ k • fwdDiff C k := by
    filter_upwards [hT, (tendsto_add_atTop_nat 1).eventually hT] with k hk hk1
    have hfd : fwdDiff T k = fwdDiff C k + μ ^ k • d := by
      rw [fwdDiff, hk1, hk, fwdDiff]
      have hp : μ ^ (k + 1) - μ ^ k = μ ^ k * (μ - 1) := by ring
      calc
        C (k + 1) + μ ^ (k + 1) • v - (C k + μ ^ k • v)
            = (C (k + 1) - C k) + (μ ^ (k + 1) • v - μ ^ k • v) := by abel
        _ = (C (k + 1) - C k) + μ ^ k • d := by rw [← sub_smul, hp, mul_smul]
    dsimp only [Z]
    rw [hfd, smul_add, smul_smul, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_smul, add_comm]
  have hZ_diff_scaled : Tendsto (fun k ↦ μ ^ k • (Z (k + 1) - Z k)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ μ⁻¹ • fwdDiff C (k + 1) - fwdDiff C k) atTop (𝓝 0) := by
      simpa using ((hdC.comp (tendsto_add_atTop_nat 1)).const_smul μ⁻¹).sub hdC
    refine hlim.congr' ?_
    filter_upwards [hZ_eq, (tendsto_add_atTop_nat 1).eventually hZ_eq] with k hk hk1
    rw [hk1, hk, add_sub_add_left_eq_sub, smul_sub, smul_smul, smul_smul, pow_succ, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hμ0, one_pow, one_mul, one_smul]
  have hscaled_ratio : Tendsto (fun k ↦ μ ^ k * (vectorShanksRatio (𝕜 := 𝕜) T k - μ))
      atTop (𝓝 0) := by
    have hnum := (hZ.inner hZ_diff_scaled).const_mul μ
    have hden : Tendsto (fun k ↦ ((‖Z k‖ : 𝕜) ^ 2)) atTop (𝓝 ((‖d‖ : 𝕜) ^ 2)) :=
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto ‖d‖ |>.comp hZ.norm).pow 2
    have hden_ne : ((‖d‖ : 𝕜) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd_ne))
    have hquot := hnum.div hden hden_ne
    simp only [inner_zero_right, mul_zero, zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hZ.eventually_ne hd_ne] with k hZk
    dsimp only [Pi.div_apply]
    have hfd0 : fwdDiff T k = μ ^ k • Z k := by
      dsimp only [Z]; rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hμ0, one_pow, one_smul]
    have hfd1 : fwdDiff T (k + 1) = μ ^ k • (μ • Z (k + 1)) := by
      dsimp only [Z]
      rw [smul_smul, ← pow_succ, smul_smul, ← mul_pow, mul_inv_cancel₀ hμ0, one_pow, one_smul]
    have hratio_sub : vectorShanksRatio (𝕜 := 𝕜) T k - μ =
        inner 𝕜 (Z k) (μ • (Z (k + 1) - Z k)) / ((‖Z k‖ : 𝕜) ^ 2) := by
      calc
        vectorShanksRatio (𝕜 := 𝕜) T k - μ
            = inner 𝕜 (Z k) (μ • Z (k + 1)) / ((‖Z k‖ : 𝕜) ^ 2) -
                inner 𝕜 (Z k) (μ • Z k) / ((‖Z k‖ : 𝕜) ^ 2) := by
              rw [vectorShanksRatio, hfd0, hfd1,
                vectorShanksRatio_scale_cancel (pow_ne_zero k hμ0),
                inner_smul_right_div_norm_sq hZk μ]
        _ = inner 𝕜 (Z k) (μ • (Z (k + 1) - Z k)) / ((‖Z k‖ : 𝕜) ^ 2) := by
              rw [← sub_div, ← inner_sub_right, ← smul_sub]
    rw [hratio_sub, inner_smul_right, inner_smul_right]; ring
  have hinv_ratio := (hratio.sub_const 1).inv₀ (sub_ne_zero.mpr hμ1)
  have hC1_sub := hC_sub.comp (tendsto_add_atTop_nat 1)
  have herr := (hinv_ratio.smul
    (((hscaled_ratio.smul_const v).add (hratio.smul hC_sub)).sub hC1_sub)).const_add sLim
  simp only [zero_smul, smul_zero, add_zero, sub_zero] at herr
  refine herr.congr' ?_
  filter_upwards [hT, (tendsto_add_atTop_nat 1).eventually hT,
    hratio.eventually_ne hμ1] with k hk hk1 hrk
  set r := vectorShanksRatio (𝕜 := 𝕜) T k
  have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hrk
  rw [vectorShanks]
  change sLim + (r - 1)⁻¹ • ((μ ^ k * (r - μ)) • v + r • (C k - sLim) - (C (k + 1) - sLim)) =
    (r - 1)⁻¹ • (r • T k - T (k + 1))
  rw [hk, hk1]
  have hcomb : r • (C k + μ ^ k • v) - (C (k + 1) + μ ^ (k + 1) • v) =
      (r - 1) • sLim + ((μ ^ k * (r - μ)) • v + r • (C k - sLim) - (C (k + 1) - sLim)) := by
    simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, pow_succ, mul_sub]
    rw [mul_comm r (μ ^ k)]; abel
  rw [hcomb, smul_add, inv_smul_smul₀ hr_sub]

/-- Asymptotic recovery of the eigenvalue `μ` by `vectorShanksRatio` on `S n = C n + μ ^ n • v`
with `C n → sLim`, `v ≠ 0`, and `1 < ‖μ‖`. -/
theorem tendsto_vectorShanksRatio_of_dilatingMode {C : ℕ → E} {sLim v : E} {μ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hv : v ≠ 0) (hμ : 1 < ‖μ‖) :
    Tendsto (vectorShanksRatio (𝕜 := 𝕜) (fun n ↦ C n + μ ^ n • v)) atTop (𝓝 μ) := by
  have hμ0 : μ ≠ 0 := rho_ne_zero_of_one_lt_norm hμ
  have hC_sub : Tendsto (fun n ↦ C n - sLim) atTop (𝓝 0) := by
    simpa [sub_self] using hC.sub_const sLim
  let W : ℕ → E := fun n ↦ v + (μ⁻¹) ^ n • (C n - sLim)
  have hW : Tendsto W atTop (𝓝 v) := by
    simpa [W] using ((tendsto_inv_pow_zero_of_one_lt_norm hμ).smul hC_sub).const_add v
  have hS : ∀ᶠ n in atTop, C n + μ ^ n • v = sLim + μ ^ n • W n :=
    Eventually.of_forall fun n ↦ by
      rw [smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hμ0, one_pow, one_smul]; abel
  exact (tendsto_rescaled_mode_and_ratio hμ0 (rho_ne_one_of_one_lt_norm hμ) hv hS hW).2.2

/-- Asymptotic recovery of the mode vector `v` by `vectorShanksMode` on `S n = C n + μ ^ n • v`
with `C n → sLim`, `v ≠ 0`, and `1 < ‖μ‖`. -/
theorem tendsto_vectorShanksMode_of_dilatingMode {C : ℕ → E} {sLim v : E} {μ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hv : v ≠ 0) (hμ : 1 < ‖μ‖) :
    Tendsto (vectorShanksMode (fun n ↦ C n + μ ^ n • v) μ) atTop (𝓝 v) := by
  have hμ0 : μ ≠ 0 := rho_ne_zero_of_one_lt_norm hμ
  have hC_sub : Tendsto (fun n ↦ C n - sLim) atTop (𝓝 0) := by
    simpa [sub_self] using hC.sub_const sLim
  let W : ℕ → E := fun n ↦ v + (μ⁻¹) ^ n • (C n - sLim)
  have hW : Tendsto W atTop (𝓝 v) := by
    simpa [W] using ((tendsto_inv_pow_zero_of_one_lt_norm hμ).smul hC_sub).const_add v
  have hS : ∀ᶠ n in atTop, C n + μ ^ n • v = sLim + μ ^ n • W n :=
    Eventually.of_forall fun n ↦ by
      rw [smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hμ0, one_pow, one_smul]; abel
  exact (tendsto_rescaled_mode_and_ratio hμ0 (rho_ne_one_of_one_lt_norm hμ) hv hS hW).2.1

/-- Asymptotic convergence of `vectorShanks S` to `sLim` on `S n = C n + μ ^ n • v` with
`C n → sLim`, `v ≠ 0`, and `1 < ‖μ‖`. -/
theorem tendsto_vectorShanks_of_dilatingMode {C : ℕ → E} {sLim v : E} {μ : 𝕜}
    (hC : Tendsto C atTop (𝓝 sLim)) (hv : v ≠ 0) (hμ : 1 < ‖μ‖) :
    Tendsto (vectorShanks (𝕜 := 𝕜) (fun n ↦ C n + μ ^ n • v)) atTop (𝓝 sLim) :=
  tendsto_vectorShanks_of_eventually_background (Eventually.of_forall fun _ ↦ rfl) hC hv
    (rho_ne_one_of_one_lt_norm hμ) (le_of_lt hμ)

end VectorShanks

/-! ### Higher-dimensional deflated vector Shanks transformation -/

section DeflatedShanks

/-- Exponential deflation sequence `D_k = S_k - μ ^ k • v` obtained by subtracting a known
exponential mode `(μ, v)`. -/
def deflatedSeq {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (S : ℕ → M) (μ : 𝕜) (v : M) (k : ℕ) : M :=
  S k - μ ^ k • v

theorem deflatedSeq_def {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (S : ℕ → M) (μ : 𝕜) (v : M) (k : ℕ) :
    deflatedSeq S μ v k = S k - μ ^ k • v := rfl

/-- Forward difference of a two-mode sequence `sLim + μ ^ k • v + δ ^ k • w`. -/
theorem fwdDiff_twoMode {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (sLim v w : M) (μ δ : 𝕜) (k : ℕ) :
    fwdDiff (fun n ↦ sLim + μ ^ n • v + δ ^ n • w) k =
      (μ ^ (k + 1) - μ ^ k) • v + (δ ^ (k + 1) - δ ^ k) • w := by
  rw [fwdDiff]; simp only [sub_smul]; abel

/-- Consecutive forward differences of a two-exponential vector sequence lie in the plane spanned
by `{v, w}`. -/
theorem fwdDiff_twoMode_mem_span {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (sLim v w : M) (μ δ : 𝕜) (k : ℕ) :
    fwdDiff (fun n ↦ sLim + μ ^ n • v + δ ^ n • w) k ∈ Submodule.span 𝕜 {v, w} := by
  rw [fwdDiff_twoMode]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Deflating the `(μ, v)` mode from `sLim + μ ^ k • v + δ ^ k • w` isolates `sLim + δ ^ k • w`. -/
@[simp]
theorem deflatedSeq_twoMode {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (sLim v w : M) (μ δ : 𝕜) (k : ℕ) :
    deflatedSeq (fun n ↦ sLim + μ ^ n • v + δ ^ n • w) μ v k = sLim + δ ^ k • w := by
  rw [deflatedSeq]; abel

/-- Forward difference of `deflatedSeq S μ v` for any sequence `S`. -/
theorem fwdDiff_deflatedSeq {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (S : ℕ → M) (μ : 𝕜) (v : M) (k : ℕ) :
    fwdDiff (deflatedSeq S μ v) k = fwdDiff S k - (μ ^ (k + 1) - μ ^ k) • v := by
  rw [fwdDiff, deflatedSeq, deflatedSeq, fwdDiff, sub_smul]; abel

/-- Forward difference of the deflated two-mode sequence equals `(δ ^ (k + 1) - δ ^ k) • w`. -/
theorem fwdDiff_deflatedSeq_twoMode {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (sLim v w : M) (μ δ : 𝕜) (k : ℕ) :
    fwdDiff (deflatedSeq (fun n ↦ sLim + μ ^ n • v + δ ^ n • w) μ v) k =
      (δ ^ (k + 1) - δ ^ k) • w := by
  have heq : deflatedSeq (fun n ↦ sLim + μ ^ n • v + δ ^ n • w) μ v = fun n ↦ sLim + δ ^ n • w :=
    funext (deflatedSeq_twoMode sLim v w μ δ)
  rw [heq, fwdDiff_const_add, fwdDiff_geom_smul]

/-- Collinearity `ΔD_{n+1} = δ • ΔD_n` of forward differences after deflating the first mode. -/
theorem fwdDiff_succ_deflatedSeq_twoMode {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (sLim v w : M) (μ δ : 𝕜) (n : ℕ) :
    fwdDiff (deflatedSeq (fun k ↦ sLim + μ ^ k • v + δ ^ k • w) μ v) (n + 1) =
      δ • fwdDiff (deflatedSeq (fun k ↦ sLim + μ ^ k • v + δ ^ k • w) μ v) n := by
  rw [fwdDiff_deflatedSeq_twoMode, fwdDiff_deflatedSeq_twoMode, smul_smul]
  congr 1
  rw [pow_succ' δ (n + 1), pow_succ' δ n, ← mul_sub]

/-- Exact recovery of the second eigenvalue `δ` by `vectorShanksRatio` on the deflated two-mode
sequence. -/
theorem vectorShanksRatio_deflatedSeq_twoMode {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {sLim v w : E} {μ δ : 𝕜}
    (hw : w ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜)
      (deflatedSeq (fun k ↦ sLim + μ ^ k • v + δ ^ k • w) μ v) n = δ := by
  rw [funext (deflatedSeq_twoMode sLim v w μ δ)]
  exact vectorShanksRatio_singleMode hw hδ0 hδ1 n

/-- Exact recovery of the second mode vector `w` by `vectorShanksMode` on the deflated two-mode
sequence. -/
theorem vectorShanksMode_deflatedSeq_twoMode {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (sLim v w : E) (μ : 𝕜) {δ : 𝕜}
    (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (n : ℕ) :
    vectorShanksMode (deflatedSeq (fun k ↦ sLim + μ ^ k • v + δ ^ k • w) μ v) δ n = w := by
  rw [funext (deflatedSeq_twoMode sLim v w μ δ)]
  exact vectorShanksMode_singleMode sLim w hδ0 hδ1 n

/-- Exact recovery of the limit `sLim` by `vectorShanks` on the deflated two-mode sequence. -/
theorem vectorShanks_deflatedSeq_twoMode {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {sLim v w : E} {μ δ : 𝕜}
    (hw : w ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (n : ℕ) :
    vectorShanks (𝕜 := 𝕜)
      (deflatedSeq (fun k ↦ sLim + μ ^ k • v + δ ^ k • w) μ v) n = sLim := by
  rw [funext (deflatedSeq_twoMode sLim v w μ δ)]
  exact vectorShanks_singleMode hw hδ0 hδ1 n

/-- Recursive `m`-mode deflation sequence subtracting `m` exponential modes `(μ i, v i)` one by
one. -/
def deflatedMultiSeq {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M] :
    (m : ℕ) → (ℕ → M) → (Fin m → 𝕜) → (Fin m → M) → ℕ → M
  | 0, S, _, _ => S
  | m + 1, S, μ, v =>
      deflatedMultiSeq m (deflatedSeq S (μ 0) (v 0)) (fun i ↦ μ i.succ) (fun i ↦ v i.succ)

@[simp, grind =]
theorem deflatedMultiSeq_zero {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (S : ℕ → M) (μ : Fin 0 → 𝕜) (v : Fin 0 → M) :
    deflatedMultiSeq 0 S μ v = S := rfl

@[simp, grind =]
theorem deflatedMultiSeq_succ {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (m : ℕ) (S : ℕ → M) (μ : Fin (m + 1) → 𝕜) (v : Fin (m + 1) → M) :
    deflatedMultiSeq (m + 1) S μ v =
      deflatedMultiSeq m (deflatedSeq S (μ 0) (v 0)) (fun i ↦ μ i.succ) (fun i ↦ v i.succ) := rfl

/-- Closed-form sum representation `deflatedMultiSeq m S μ v k = S k - ∑ i, μ i ^ k • v i`. -/
theorem deflatedMultiSeq_eq_sub_sum {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (m : ℕ) (S : ℕ → M) (μ : Fin m → 𝕜) (v : Fin m → M) (k : ℕ) :
    deflatedMultiSeq m S μ v k = S k - ∑ i : Fin m, (μ i) ^ k • v i := by
  induction m generalizing S with
  | zero => simp
  | succ m ih => rw [deflatedMultiSeq_succ, ih, deflatedSeq, Fin.sum_univ_succ]; abel

/-- Exact recovery of `sLim` after deflating all `m` exponential modes from
`sLim + ∑ i : Fin m, (μ i) ^ k • v i`. -/
@[simp]
theorem deflatedMultiSeq_multiMode {𝕜 M : Type*} [Semiring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (m : ℕ) (sLim : M) (μ : Fin m → 𝕜) (v : Fin m → M) (k : ℕ) :
    deflatedMultiSeq m (fun n ↦ sLim + ∑ i : Fin m, (μ i) ^ n • v i) μ v k = sLim := by
  rw [deflatedMultiSeq_eq_sub_sum, add_sub_cancel_right]

/-- Forward differences of an `m`-mode sequence lie in the subspace spanned by the mode vectors. -/
theorem fwdDiff_multiMode_mem_span {𝕜 M : Type*} [Ring 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (m : ℕ) (sLim : M) (μ : Fin m → 𝕜) (v : Fin m → M) (k : ℕ) :
    fwdDiff (fun n ↦ sLim + ∑ i : Fin m, (μ i) ^ n • v i) k ∈
      Submodule.span 𝕜 (Set.range v) := by
  have hfd : fwdDiff (fun n ↦ sLim + ∑ i : Fin m, (μ i) ^ n • v i) k =
      ∑ i : Fin m, ((μ i) ^ (k + 1) - (μ i) ^ k) • v i := by
    rw [fwdDiff_const_add, fwdDiff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm
  rw [hfd]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Exact recovery of `sLim` by `vectorShanks` after deflating `m` modes from an `(m + 1)`-mode
vector sequence `sLim + (∑ i, (μ i) ^ k • v i) + δ ^ k • w`. -/
theorem vectorShanks_deflatedMultiSeq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (m : ℕ) {sLim w : E} (μ : Fin m → 𝕜) (v : Fin m → E) {δ : 𝕜}
    (hw : w ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (n : ℕ) :
    vectorShanks (𝕜 := 𝕜)
      (deflatedMultiSeq m (fun k ↦ sLim + (∑ i : Fin m, (μ i) ^ k • v i) + δ ^ k • w) μ v) n =
        sLim := by
  have heq : deflatedMultiSeq m (fun k ↦ sLim + (∑ i : Fin m, (μ i) ^ k • v i) + δ ^ k • w) μ v =
      fun k ↦ sLim + δ ^ k • w := by ext k; rw [deflatedMultiSeq_eq_sub_sum]; abel
  rw [heq]
  exact vectorShanks_singleMode hw hδ0 hδ1 n

end DeflatedShanks

end Papers.arxiv_2508_12342
