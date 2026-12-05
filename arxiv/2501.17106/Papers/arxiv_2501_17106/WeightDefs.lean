module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2501_17106.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Nonlinear Weights and WLS Extrapolation

Core one-dimensional nonlinear weight designs (SW, IW, UW, tuned $\lambda$-UW, GAW), total
variation regularization parameters, and rectangular Vandermonde weighted least-squares (WLS)
polynomial extrapolation (`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Sections 4.2–4.6), formalized
under standard Lean axioms.

## Main declarations

- **Nonlinear weights and total-variation regularization**: `swWeight`, `iwSigma`, `iwSigmaBeta`,
  `iwTau`, `iwRho`, `iwWeight`, `tvStepAvg1D`, `tvBeta1D`, `uwWeight`, `uwExtrap`,
  `uwLocalExtrap`, `tunedWeight`, `gawRho`, `gawWeight`.
- **Weighted least-squares extrapolation**: `vandermondeRect`, `wlsPolyCoeff`, `wlsExtrap`,
  `wlsCombinedExtrap`, `wlsGawExtrap`, `wlsTunedUwExtrap`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`).

## Formalization Notes

- In Section 4.5, pairing the global-interval minimum `minSubSmoothInd`
  ($IS_{r_0}$) with the local-interval average `avgLocalSmoothInd` ($I_r^*$) does not guarantee
  $IS_{r_0} \le I_r^*$ (see `WeightsGlobal.lean`); `minLocalSmoothInd` ($IS_{r_0}^{\mathrm{loc}}$)
  and `uwLocalExtrap` provide the matching local-interval minimum satisfying $0 \le \omega \le 1$.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2501_17106

/-! ### Nonlinear Weight Designs and Rectangular Vandermonde WLS Extrapolation -/

section WeightsAndWLS

/-- Simple weights (SW): $1 - (1 - ((IS_k + \varepsilon)/(I_k + \varepsilon))^{s_1})^{s_2}$,
optionally capped above by `1` when `capped = true` (for $r_0 + 1 \le k \le r$). -/
noncomputable def swWeight (capped : Bool) (ISk Ik ε : ℝ) (s₁ s₂ : ℕ) : ℝ :=
  let raw := 1 - (1 - ((ISk + ε) / (Ik + ε)) ^ s₁) ^ s₂
  if capped then min raw 1 else raw

theorem swWeight_def (capped : Bool) (ISk Ik ε : ℝ) (s₁ s₂ : ℕ) :
    swWeight capped ISk Ik ε s₁ s₂ =
      if capped then min (1 - (1 - ((ISk + ε) / (Ik + ε)) ^ s₁) ^ s₂) 1
      else 1 - (1 - ((ISk + ε) / (Ik + ε)) ^ s₁) ^ s₂ := by rfl

@[simp, grind =] theorem swWeight_zero_ratio (capped : Bool) {Ik ε : ℝ} (s₂ : ℕ) :
    swWeight capped (-ε) Ik ε 1 s₂ = 0 := by
  rw [swWeight_def]; cases capped <;> simp

/-- Unit-interval bounds `0 ≤ swWeight ≤ 1` when `0 ≤ ISk + ε ≤ Ik + ε` and `0 < Ik + ε`. -/
theorem swWeight_mem_Icc (capped : Bool) {ISk Ik ε : ℝ} (hIS : 0 ≤ ISk + ε)
    (hle : ISk + ε ≤ Ik + ε) (hpos : 0 < Ik + ε) (s₁ s₂ : ℕ) :
    swWeight capped ISk Ik ε s₁ s₂ ∈ Set.Icc 0 1 := by
  have hq0 : 0 ≤ (ISk + ε) / (Ik + ε) := div_nonneg hIS hpos.le
  have hq1 : (ISk + ε) / (Ik + ε) ≤ 1 := (div_le_one hpos).mpr hle
  have hp0 : 0 ≤ ((ISk + ε) / (Ik + ε)) ^ s₁ := pow_nonneg hq0 s₁
  have hp1 : ((ISk + ε) / (Ik + ε)) ^ s₁ ≤ 1 := pow_le_one₀ hq0 hq1
  have hr0 : 0 ≤ 1 - ((ISk + ε) / (Ik + ε)) ^ s₁ := sub_nonneg.mpr hp1
  have hr1 : 1 - ((ISk + ε) / (Ik + ε)) ^ s₁ ≤ 1 := sub_le_self 1 hp0
  have hraw : 1 - (1 - ((ISk + ε) / (Ik + ε)) ^ s₁) ^ s₂ ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ hr0 hr1), sub_le_self 1 (pow_nonneg hr0 s₂)⟩
  rw [swWeight_def]
  cases capped
  · simpa using hraw
  · exact ⟨le_min hraw.1 zero_le_one, min_le_right _ _⟩

/-- Improved weights ratio $\sigma_k = \min\{(IS + \varepsilon)/(I_k + \varepsilon), 1\}$. -/
noncomputable def iwSigma (ISk Ik ε : ℝ) : ℝ := min ((ISk + ε) / (Ik + ε)) 1
theorem iwSigma_def (ISk Ik ε : ℝ) : iwSigma ISk Ik ε = min ((ISk + ε) / (Ik + ε)) 1 := by rfl

/-- Regularized improved weights ratio $\sigma_k(\beta) = (IS_k + \beta) / (I_k + \beta)$. -/
noncomputable def iwSigmaBeta (ISk Ik β : ℝ) : ℝ := (ISk + β) / (Ik + β)
theorem iwSigmaBeta_def (ISk Ik β : ℝ) : iwSigmaBeta ISk Ik β = (ISk + β) / (Ik + β) := by rfl
@[simp, grind =] theorem iwSigmaBeta_self {Ik β : ℝ} (h : Ik + β ≠ 0) :
    iwSigmaBeta Ik Ik β = 1 := div_self h

/-- Improved weights ratio $\tau_k = I_k / \mathrm{denom}$ (with $\mathrm{denom} = IM_k$ or
$I_r$). -/
noncomputable def iwTau (Ik denom : ℝ) : ℝ := Ik / denom
theorem iwTau_def (Ik denom : ℝ) : iwTau Ik denom = Ik / denom := by rfl
@[simp, grind =] theorem iwTau_zero_left (denom : ℝ) : iwTau 0 denom = 0 := by simp [iwTau_def]

/-- Improved weights exponentiated ratio $\rho_k = \tau ((1 - \sigma) / \sigma)^d$. -/
noncomputable def iwRho (σ τ : ℝ) (d : ℕ) : ℝ := τ * ((1 - σ) / σ) ^ d
theorem iwRho_def (σ τ : ℝ) (d : ℕ) : iwRho σ τ d = τ * ((1 - σ) / σ) ^ d := by rfl
@[simp, grind =] theorem iwRho_one_sigma (τ : ℝ) {d : ℕ} (hd : 0 < d) : iwRho 1 τ d = 0 := by
  simp [iwRho_def, zero_pow hd.ne']

/-- Improved weights formula $\omega_k = 1 / (1 + \rho)$. -/
noncomputable def iwWeight (ρ : ℝ) : ℝ := 1 / (1 + ρ)
theorem iwWeight_def (ρ : ℝ) : iwWeight ρ = 1 / (1 + ρ) := by rfl
@[simp, grind =] theorem iwWeight_zero : iwWeight 0 = 1 := by simp [iwWeight_def]

/-- For `0 ≤ ρ`, `iwWeight ρ` lies in `(0, 1]`. -/
theorem iwWeight_mem_Ioc {ρ : ℝ} (hρ : 0 ≤ ρ) : iwWeight ρ ∈ Set.Ioc 0 1 := by
  rw [iwWeight_def]
  have h1 : 1 ≤ 1 + ρ := le_add_of_nonneg_right hρ
  exact ⟨div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one h1), (div_le_one (by linarith)).mpr h1⟩

/-- Global 1D average undivided difference $\frac{1}{n} \sum_{j=1}^n |u_j - u_{j-1}|$. -/
noncomputable def tvStepAvg1D (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, |u j - u (j - 1)|
theorem tvStepAvg1D_def (u : ℕ → ℝ) (n : ℕ) :
    tvStepAvg1D u n = (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, |u j - u (j - 1)| := by rfl
@[simp, grind =] theorem tvStepAvg1D_zero (u : ℕ → ℝ) : tvStepAvg1D u 0 = 0 := by
  simp [tvStepAvg1D_def]
@[simp] theorem tvStepAvg1D_const (c : ℝ) (n : ℕ) : tvStepAvg1D (fun _ ↦ c) n = 0 := by
  simp [tvStepAvg1D_def]
@[simp] theorem tvStepAvg1D_add_const (u : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    tvStepAvg1D (fun j ↦ u j + c) n = tvStepAvg1D u n := by
  simp [tvStepAvg1D_def]

/-- Scaling equivariance of `tvStepAvg1D`. -/
theorem tvStepAvg1D_smul (u : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    tvStepAvg1D (fun j ↦ c * u j) n = |c| * tvStepAvg1D u n := by
  rw [tvStepAvg1D_def, tvStepAvg1D_def]
  have hterm : ∀ j ∈ Finset.Icc 1 n, |c * u j - c * u (j - 1)| = |c| * |u j - u (j - 1)| := by
    intro j _; rw [← mul_sub, abs_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- Nonnegativity of `tvStepAvg1D`. -/
theorem tvStepAvg1D_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ tvStepAvg1D u n :=
  mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Data-driven regularization parameter $\beta = \bigl(\frac{1}{n}\sum_{j=1}^n |u_j - u_{j-1}|
\bigr)^{2 r_0}$. -/
noncomputable def tvBeta1D (u : ℕ → ℝ) (n r0 : ℕ) : ℝ :=
  (tvStepAvg1D u n) ^ (2 * r0)
theorem tvBeta1D_def (u : ℕ → ℝ) (n r0 : ℕ) :
    tvBeta1D u n r0 = (tvStepAvg1D u n) ^ (2 * r0) := by rfl
@[simp, grind =] theorem tvBeta1D_zero_r0 (u : ℕ → ℝ) (n : ℕ) : tvBeta1D u n 0 = 1 := by
  simp [tvBeta1D_def]
@[simp] theorem tvBeta1D_add_const (u : ℕ → ℝ) (c : ℝ) (n r0 : ℕ) :
    tvBeta1D (fun j ↦ u j + c) n r0 = tvBeta1D u n r0 := by
  simp [tvBeta1D_def]
theorem tvBeta1D_nonneg (u : ℕ → ℝ) (n r0 : ℕ) : 0 ≤ tvBeta1D u n r0 :=
  pow_nonneg (tvStepAvg1D_nonneg u n) _

/-- Unique weight (UW):
$1 - (1 - ((IS_{r_0} + \varepsilon) / (I_r^* + \varepsilon))^{s_1})^{s_2}$. -/
noncomputable def uwWeight (ISr0 IrStar ε : ℝ) (s₁ s₂ : ℕ) : ℝ :=
  1 - (1 - ((ISr0 + ε) / (IrStar + ε)) ^ s₁) ^ s₂
theorem uwWeight_def (ISr0 IrStar ε : ℝ) (s₁ s₂ : ℕ) :
    uwWeight ISr0 IrStar ε s₁ s₂ = 1 - (1 - ((ISr0 + ε) / (IrStar + ε)) ^ s₁) ^ s₂ := by rfl

/-- Unit-interval bounds `0 ≤ uwWeight ≤ 1` when `0 ≤ ISr0 + ε ≤ IrStar + ε` and `0 < IrStar + ε`.
-/
theorem uwWeight_mem_Icc {ISr0 IrStar ε : ℝ} (hIS : 0 ≤ ISr0 + ε) (hle : ISr0 + ε ≤ IrStar + ε)
    (hpos : 0 < IrStar + ε) (s₁ s₂ : ℕ) :
    uwWeight ISr0 IrStar ε s₁ s₂ ∈ Set.Icc 0 1 := by
  simpa [uwWeight_def, swWeight_def] using swWeight_mem_Icc false hIS hle hpos s₁ s₂

/-- Literal unique-weight extrapolation $(1 - \omega) u_{i_0} + \omega p_r(x_*)$ pairing
`minSubSmoothInd` with `avgLocalSmoothInd`. -/
noncomputable def uwExtrap (x u : ℕ → ℝ) (r r0 : ℕ) (xStar ε : ℝ) (s₁ s₂ : ℕ) : ℝ :=
  let ω := uwWeight (minSubSmoothInd x u r r0 r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂
  (1 - ω) * u (greedyLeft x r xStar 0) +
    ω * (extrapPoly x u (greedyLeft x r xStar r) r).eval xStar

theorem uwExtrap_def (x u : ℕ → ℝ) (r r0 : ℕ) (xStar ε : ℝ) (s₁ s₂ : ℕ) :
    uwExtrap x u r r0 xStar ε s₁ s₂ =
      let ω := uwWeight (minSubSmoothInd x u r r0 r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂
      (1 - ω) * u (greedyLeft x r xStar 0) +
        ω * (extrapPoly x u (greedyLeft x r xStar r) r).eval xStar := by rfl

/-- Repaired local unique-weight extrapolation $(1 - \omega) u_{i_0} + \omega p_r(x_*)$ pairing
`minLocalSmoothInd` with `avgLocalSmoothInd` so that $\omega \in [0, 1]$ unconditionally. -/
noncomputable def uwLocalExtrap (x u : ℕ → ℝ) (r r0 : ℕ) (xStar ε : ℝ) (s₁ s₂ : ℕ) : ℝ :=
  let ω := uwWeight (minLocalSmoothInd x u r r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂
  (1 - ω) * u (greedyLeft x r xStar 0) +
    ω * (extrapPoly x u (greedyLeft x r xStar r) r).eval xStar

theorem uwLocalExtrap_def (x u : ℕ → ℝ) (r r0 : ℕ) (xStar ε : ℝ) (s₁ s₂ : ℕ) :
    uwLocalExtrap x u r r0 xStar ε s₁ s₂ =
      let ω := uwWeight (minLocalSmoothInd x u r r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂
      (1 - ω) * u (greedyLeft x r xStar 0) +
        ω * (extrapPoly x u (greedyLeft x r xStar r) r).eval xStar := by rfl

/-- Tuned weight map $F_\lambda(\omega) = (e^{\lambda \omega} - 1) / (e^\lambda - 1)$ for
$\lambda \neq 0$, and $\omega$ for $\lambda = 0$. -/
noncomputable def tunedWeight (lam ω : ℝ) : ℝ :=
  if lam = 0 then ω else (Real.exp (lam * ω) - 1) / (Real.exp lam - 1)

theorem tunedWeight_def (lam ω : ℝ) :
    tunedWeight lam ω = if lam = 0 then ω else (Real.exp (lam * ω) - 1) / (Real.exp lam - 1) :=
  by rfl

@[simp, grind =] theorem tunedWeight_zero_lam (ω : ℝ) : tunedWeight 0 ω = ω := by
  simp [tunedWeight_def]
@[simp, grind =] theorem tunedWeight_zero_omega (lam : ℝ) : tunedWeight lam 0 = 0 := by
  rw [tunedWeight_def]; split_ifs <;> simp
@[simp, grind =] theorem tunedWeight_one_omega (lam : ℝ) : tunedWeight lam 1 = 1 := by
  rw [tunedWeight_def]
  split_ifs with h
  · rfl
  · have hexp : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (by simp [h])
    simp [div_self hexp]

/-- Explicit formula for `tunedWeight` when `lam ≠ 0`. -/
theorem tunedWeight_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (ω : ℝ) :
    tunedWeight lam ω = (Real.exp (lam * ω) - 1) / (Real.exp lam - 1) := by
  rw [tunedWeight_def]; split_ifs with h
  · exact absurd h hlam
  · rfl

/-- Unit-interval invariance of `tunedWeight` for `ω ∈ [0, 1]`. -/
theorem tunedWeight_mem_Icc (lam : ℝ) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    tunedWeight lam ω ∈ Set.Icc 0 1 := by
  by_cases hlam : lam = 0
  · subst hlam; simpa using ⟨hω0, hω1⟩
  · rw [tunedWeight_of_ne_zero hlam]
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have hden : Real.exp lam - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)
      have hnum0 : Real.exp (lam * ω) - 1 ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le hω0))
      have hnum1 : Real.exp lam - 1 ≤ Real.exp (lam * ω) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (le_mul_of_le_one_right hneg.le hω1)) 1
      exact ⟨div_nonneg_of_nonpos hnum0 hden.le, (div_le_one_of_neg hden).mpr hnum1⟩
    · have hden : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      have hnum0 : 0 ≤ Real.exp (lam * ω) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hpos.le hω0))
      have hnum1 : Real.exp (lam * ω) - 1 ≤ Real.exp lam - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hpos.le hω1)) 1
      exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnum1⟩

/-- Harmonic-to-arithmetic smoothness ratio $\rho = IS_{r_0}^*(m) / I_r^*(m)$ used in the
global average weight (GAW), guarded to `0` when $r < r_0$ or the arithmetic mean vanishes. -/
noncomputable def gawRho (x u : ℕ → ℝ) (r r0 m : ℕ) (ε : ℝ) : ℝ :=
  if _hr : r0 ≤ r then
    let arith := (1 / ((r - r0 + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m
    if _ha : arith = 0 then 0 else harmLocalSmoothInd x u r r0 m ε / arith
  else 0

theorem gawRho_def (x u : ℕ → ℝ) (r r0 m : ℕ) (ε : ℝ) :
    gawRho x u r r0 m ε =
      if _hr : r0 ≤ r then
        let arith := (1 / ((r - r0 + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m
        if _ha : arith = 0 then 0 else harmLocalSmoothInd x u r r0 m ε / arith
      else 0 := by rfl

/-- Explicit positive-case formula for `gawRho`. -/
theorem gawRho_eq_of_pos {x u : ℕ → ℝ} {r r0 m : ℕ} {ε : ℝ} (hr : r0 ≤ r)
    (hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m) :
    gawRho x u r r0 m ε =
      ((r - r0 + 1 : ℕ) : ℝ) ^ 2 /
        ((∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m) *
          (∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m)) := by
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m :=
    Finset.sum_pos (fun j hj ↦ hpos j hj) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
  have hinv_pos :
      0 < ∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m :=
    Finset.sum_pos (fun j hj ↦ div_pos zero_lt_one (hpos j hj))
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
  have hN_pos : (0 : ℝ) < ((r - r0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have harith_ne : (1 / ((r - r0 + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m ≠ 0 :=
    (mul_pos (div_pos zero_lt_one hN_pos) hsum_pos).ne'
  rw [gawRho_def]
  split_ifs
  dsimp only
  split_ifs with ha
  · exact absurd ha harith_ne
  · rw [harmLocalSmoothInd_eq_of_pos hr hpos]
    field_simp [hN_pos.ne', hsum_pos.ne', hinv_pos.ne']

/-- Unit-interval membership `gawRho ∈ [0, 1]`. -/
theorem gawRho_mem_Icc (x u : ℕ → ℝ) (r r0 m : ℕ) (ε : ℝ) :
    gawRho x u r r0 m ε ∈ Set.Icc 0 1 := by
  by_cases hr : r0 ≤ r
  · by_cases hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m
    · rw [gawRho_eq_of_pos hr hpos]
      have hsum_pos : 0 < ∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m :=
        Finset.sum_pos (fun j hj ↦ hpos j hj) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
      have hinv_pos :
          0 < ∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m :=
        Finset.sum_pos (fun j hj ↦ div_pos zero_lt_one (hpos j hj))
          ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 0 (r - r0))
        (fun j ↦ Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m))
        (fun j ↦ 1 / Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m))
      have hlhs : ∑ j ∈ Finset.Icc 0 (r - r0),
          Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m) *
            (1 / Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m)) =
          ((r - r0 + 1 : ℕ) : ℝ) := by
        have hterm : ∀ j ∈ Finset.Icc 0 (r - r0),
            Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m) *
              (1 / Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m)) = 1 := fun j hj ↦ by
          have hsq := (Real.sqrt_pos.mpr (hpos j hj)).ne'
          field_simp [hsq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        simp
      have hsq1 : ∑ j ∈ Finset.Icc 0 (r - r0),
          Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m) ^ 2 =
          ∑ j ∈ Finset.Icc 0 (r - r0), (localSubSmoothInd x u r0 j + ε) ^ m :=
        Finset.sum_congr rfl fun j hj ↦ Real.sq_sqrt (hpos j hj).le
      have hsq2 : ∑ j ∈ Finset.Icc 0 (r - r0),
          (1 / Real.sqrt ((localSubSmoothInd x u r0 j + ε) ^ m)) ^ 2 =
          ∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m :=
        Finset.sum_congr rfl fun j hj ↦ by rw [div_pow, one_pow, Real.sq_sqrt (hpos j hj).le]
      rw [hlhs, hsq1, hsq2] at hcs
      exact ⟨div_nonneg (sq_nonneg _) (mul_pos hsum_pos hinv_pos).le,
        (div_le_one (mul_pos hsum_pos hinv_pos)).mpr hcs⟩
    · rw [gawRho_def]
      split_ifs
      dsimp only
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [harmLocalSmoothInd_eq_zero_of_not_pos hpos, zero_div]
        exact ⟨le_rfl, zero_le_one⟩
  · rw [gawRho_def]; split_ifs
    exact ⟨le_rfl, zero_le_one⟩

/-- Global average weight (GAW): $\omega = (1 - (1 - \rho)^{s_1})^{s_2}$. -/
def gawWeight (ρ : ℝ) (s₁ s₂ : ℕ) : ℝ := (1 - (1 - ρ) ^ s₁) ^ s₂
theorem gawWeight_def (ρ : ℝ) (s₁ s₂ : ℕ) :
    gawWeight ρ s₁ s₂ = (1 - (1 - ρ) ^ s₁) ^ s₂ := by rfl

@[simp, grind =] theorem gawWeight_zero (s₁ : ℕ) {s₂ : ℕ} (hs₂ : 0 < s₂) :
    gawWeight 0 s₁ s₂ = 0 := by simp [gawWeight_def, zero_pow hs₂.ne']
@[simp, grind =] theorem gawWeight_one {s₁ : ℕ} (hs₁ : 0 < s₁) (s₂ : ℕ) :
    gawWeight 1 s₁ s₂ = 1 := by simp [gawWeight_def, zero_pow hs₁.ne']

/-- Unit-interval bounds `0 ≤ gawWeight ≤ 1` when `ρ ∈ [0, 1]`. -/
theorem gawWeight_mem_Icc {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s₁ s₂ : ℕ) :
    gawWeight ρ s₁ s₂ ∈ Set.Icc 0 1 := by
  rw [gawWeight_def]
  have hr0 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hr1 : 1 - ρ ≤ 1 := sub_le_self 1 hρ0
  have hb0 : 0 ≤ 1 - (1 - ρ) ^ s₁ := sub_nonneg.mpr (pow_le_one₀ hr0 hr1)
  have hb1 : 1 - (1 - ρ) ^ s₁ ≤ 1 := sub_le_self 1 (pow_nonneg hr0 s₁)
  exact ⟨pow_nonneg hb0 s₂, pow_le_one₀ hb0 hb1⟩

/-- Rectangular `(R + 1) × (r + 1)` Vandermonde design matrix via `Matrix.rectVandermonde`. -/
def vandermondeRect (R r : ℕ) (x : ℕ → ℝ) : Matrix (Fin (R + 1)) (Fin (r + 1)) ℝ :=
  Matrix.rectVandermonde (fun i : Fin (R + 1) ↦ x i.1) 1 (r + 1)

theorem vandermondeRect_def (R r : ℕ) (x : ℕ → ℝ) :
    vandermondeRect R r x =
      Matrix.rectVandermonde (fun i : Fin (R + 1) ↦ x i.1) 1 (r + 1) := by rfl

@[simp, grind =] theorem vandermondeRect_apply (R r : ℕ) (x : ℕ → ℝ) (i : Fin (R + 1))
    (j : Fin (r + 1)) :
    vandermondeRect R r x i j = x i.1 ^ j.1 := by
  simp [vandermondeRect_def, Matrix.rectVandermonde_apply]

/-- Minimum-norm Euclidean least-squares polynomial coefficient vector of degree at most `r`
fitted to nodal data `(x i, u i)_{i=0}^R` via `(vandermondeRect R r x).pinv`. -/
noncomputable def wlsPolyCoeff (R r : ℕ) (x u : ℕ → ℝ) : EuclideanSpace ℝ (Fin (r + 1)) :=
  (vandermondeRect R r x).pinv.toEuclideanLin (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1))

theorem wlsPolyCoeff_def (R r : ℕ) (x u : ℕ → ℝ) :
    wlsPolyCoeff R r x u =
      (vandermondeRect R r x).pinv.toEuclideanLin
        (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)) := by rfl

/-- `wlsPolyCoeff R r x u` is a Euclidean least-squares minimizer for `vandermondeRect R r x`. -/
theorem wlsPolyCoeff_isLeastSquaresSol (R r : ℕ) (x u : ℕ → ℝ) :
    (vandermondeRect R r x).IsLeastSquaresSol
      (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)) (wlsPolyCoeff R r x u) := by
  let b : EuclideanSpace ℝ (Fin (R + 1)) := WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)
  rw [wlsPolyCoeff_def]
  exact Matrix.isLeastSquaresSol_pinv (𝕜 := ℝ) (vandermondeRect R r x) b

/-- Weighted least-squares polynomial evaluation $p(x_*) = \sum_{j=0}^r a_j x_*^j$. -/
noncomputable def wlsExtrap (R r : ℕ) (x u : ℕ → ℝ) (xStar : ℝ) : ℝ :=
  ∑ j : Fin (r + 1), wlsPolyCoeff R r x u j * xStar ^ j.1

theorem wlsExtrap_def (R r : ℕ) (x u : ℕ → ℝ) (xStar : ℝ) :
    wlsExtrap R r x u xStar = ∑ j : Fin (r + 1), wlsPolyCoeff R r x u j * xStar ^ j.1 := by rfl

@[simp, grind =] theorem wlsExtrap_zero_xStar (R r : ℕ) (x u : ℕ → ℝ) :
    wlsExtrap R r x u 0 = wlsPolyCoeff R r x u 0 := by
  rw [wlsExtrap_def, Fin.sum_univ_succ]; simp

/-- Combined WLS extrapolation $u_* = \omega z_* + (1 - \omega) v_*$. -/
def wlsCombinedExtrap (ω zStar vStar : ℝ) : ℝ := ω * zStar + (1 - ω) * vStar
theorem wlsCombinedExtrap_def (ω zStar vStar : ℝ) :
    wlsCombinedExtrap ω zStar vStar = ω * zStar + (1 - ω) * vStar := by rfl
@[simp, grind =] theorem wlsCombinedExtrap_zero (zStar vStar : ℝ) :
    wlsCombinedExtrap 0 zStar vStar = vStar := by simp [wlsCombinedExtrap_def]
@[simp, grind =] theorem wlsCombinedExtrap_one (zStar vStar : ℝ) :
    wlsCombinedExtrap 1 zStar vStar = zStar := by simp [wlsCombinedExtrap_def]
@[simp, grind =] theorem wlsCombinedExtrap_self (ω v : ℝ) :
    wlsCombinedExtrap ω v v = v := by rw [wlsCombinedExtrap_def]; ring

/-- Step-by-step WLS-GAW extrapolation algorithm blending `wlsExtrap R r x u xStar` with the
closest-node reference value `u i₀` via `gawWeight` on the `(R + 1)`-point stencil. -/
noncomputable def wlsGawExtrap (R r r0 m s₁ s₂ : ℕ) (x u : ℕ → ℝ) (xStar ε : ℝ) : ℝ :=
  let ω := gawWeight (gawRho x u R r0 m ε) s₁ s₂
  wlsCombinedExtrap ω (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0))

theorem wlsGawExtrap_def (R r r0 m s₁ s₂ : ℕ) (x u : ℕ → ℝ) (xStar ε : ℝ) :
    wlsGawExtrap R r r0 m s₁ s₂ x u xStar ε =
      wlsCombinedExtrap (gawWeight (gawRho x u R r0 m ε) s₁ s₂)
        (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0)) := by rfl

/-- Combined WLS-$\lambda$-UW extrapolation blending `wlsExtrap R r x u xStar` with `u i₀` via
`tunedWeight lam` applied to the local UW weight on the `(R + 1)`-point stencil. -/
noncomputable def wlsTunedUwExtrap (R r r0 s₁ s₂ : ℕ) (lam : ℝ) (x u : ℕ → ℝ) (xStar ε : ℝ) : ℝ :=
  let ω₀ := uwWeight (minLocalSmoothInd x u R r0) (avgLocalSmoothInd x u R r0) ε s₁ s₂
  wlsCombinedExtrap (tunedWeight lam ω₀) (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0))

theorem wlsTunedUwExtrap_def (R r r0 s₁ s₂ : ℕ) (lam : ℝ) (x u : ℕ → ℝ) (xStar ε : ℝ) :
    wlsTunedUwExtrap R r r0 s₁ s₂ lam x u xStar ε =
      wlsCombinedExtrap
        (tunedWeight lam
          (uwWeight (minLocalSmoothInd x u R r0) (avgLocalSmoothInd x u R r0) ε s₁ s₂))
        (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0)) := by rfl

end WeightsAndWLS

end Papers.arxiv_2501_17106
