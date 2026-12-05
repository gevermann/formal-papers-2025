module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Ruchiev, Bryn Davies, "Energy
   estimates for wave amplification in quasiperiodic Fibonacci time-modulated media",
   arXiv:2511.11140 (v1), https://arxiv.org/abs/2511.11140v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_11140.SuperKGaps

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Wave Energy Amplification and Supercell Growth Rate Convergence

This module formalizes instantaneous wave energy `E_j = |\alpha_j|^2 + |\beta_j|^2`,
piecewise-constant energy conservation between temporal interfaces, stroboscopic exponential
energy amplification in `$k$` gaps, the supercell growth rate
`r_n = \log(\lambda_{\mathcal{F}_n}) / \mathbb{F}_n`, its convergence `r_n \to R \in (0, \infty)`
in super `$k$` gaps, and an explicit physical Fibonacci time quasicrystal instantiation.

## Main declarations

- `waveEnergy`: instantaneous mode energy `E(\alpha, \beta) = |\alpha|^2 + |\beta|^2`.
- `waveEnergy_propTransferMatrix_mulVec`: conservation of `waveEnergy` on any interval where
  `\Omega(t)` is constant.
- `waveEnergy_eigenpair_pow_tendsto`: stroboscopic exponential energy amplification
  `E(M^j (A v_1 + B v_2)) / (\|A\|^2 E(v_1) \exp(2 \log(\|\lambda_1\|) j)) \to 1`.
- `maxEigenvalueNorm`, `maxEigenvalueNorm_add_inv_eq_abs`,
  `max_eigenpair_norm_eq_maxEigenvalueNorm`: maximal eigenvalue modulus
  `\lambda = (|x| + \sqrt{x^2 - 4}) / 2` in a `$k$` gap (`|x| = \lambda + 1/\lambda`).
- `supercellGrowthRate`: supercell exponential growth rate
  `r_n = \log(\lambda_{\mathcal{F}_n}) / \mathbb{F}_n`.
- `tendsto_supercellGrowthRate_of_escape_regime`: convergence
  `\lim_{n \to \infty} r_n = R \in (0, \infty)` and
  `r_n - \log |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_n})| / \mathbb{F}_n \to 0` in super `$k$` gaps.
- `physical_ftq_superKGap_and_positive_growth_rate_witness`: concrete physical realization with
  `c = 1`, `\varepsilon_0 = 1`, `\varepsilon_A = 0.8`, `\varepsilon_B = 0.6` exhibiting a
  super `$k$` gap and strictly positive asymptotic energy growth rate `R > 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.11140v1`):
- Wave energy and exponential growth (`\eqref{eq:energy}`, `main.tex:203-214`) —
  `waveEnergy`, `waveEnergy_propTransferMatrix_mulVec`, `waveEnergy_ge_abs_lorentzNorm`,
  `waveEnergy_eigenpair_pow_tendsto`.
- Supercell growth rate convergence (`\eqref{219}`, `main.tex:215-221`) —
  `maxEigenvalueNorm`, `maxEigenvalueNorm_add_inv_eq_abs`,
  `max_eigenpair_norm_eq_maxEigenvalueNorm`, `supercellGrowthRate`,
  `tendsto_supercellGrowthRate_of_escape_regime`.
- Physical numerical example parameters (`main.tex:166, 228`) —
  `physical_ftq_superKGap_and_positive_growth_rate_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11140

open Filter Topology

/-! ### Wave Energy, Piecewise-Constant Conservation, and Stroboscopic Growth -/

/-- Instantaneous wave energy `E_j = |\alpha_j|^2 + |\beta_j|^2` (`main.tex:204-206`). -/
noncomputable def waveEnergy (w : Fin 2 → ℂ) : ℝ :=
  ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2

/-- Definitional unfolding of `waveEnergy`. -/
lemma waveEnergy_def (w : Fin 2 → ℂ) :
    waveEnergy w = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  simp [waveEnergy]

/-- `waveEnergy` is always non-negative. -/
lemma waveEnergy_nonneg (w : Fin 2 → ℂ) : 0 ≤ waveEnergy w := by
  rw [waveEnergy_def]
  positivity

/-- `waveEnergy w = 0` if and only if `w = 0`. -/
lemma waveEnergy_eq_zero_iff (w : Fin 2 → ℂ) : waveEnergy w = 0 ↔ w = 0 := by
  rw [waveEnergy_def]
  constructor
  · intro h
    have h0 : ‖w 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]
    have h1 : ‖w 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]
    ext i
    fin_cases i
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · rintro rfl
    simp

/-- `waveEnergy (c • w) = ‖c‖ ^ 2 * waveEnergy w`. -/
lemma waveEnergy_smul (c : ℂ) (w : Fin 2 → ℂ) :
    waveEnergy (c • w) = ‖c‖ ^ 2 * waveEnergy w := by
  simp only [waveEnergy_def, Pi.smul_apply, smul_eq_mul, norm_mul]
  ring

/-- On any interval where `\Omega(t)` is constant, `waveEnergy` is conserved under
free-propagation transfer (`main.tex:207`). -/
theorem waveEnergy_propTransferMatrix_mulVec (Ω τ : ℝ) (w : Fin 2 → ℂ) :
    waveEnergy ((propTransferMatrix Ω τ).mulVec w) = waveEnergy w := by
  have hnorm_neg : ‖Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hnorm_pos : ‖Complex.exp (Complex.I * (Ω : ℂ) * (τ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  simp only [waveEnergy_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    propTransferMatrix_zero_zero, propTransferMatrix_zero_one,
    propTransferMatrix_one_zero, propTransferMatrix_one_one, zero_mul, add_zero, zero_add,
    norm_mul, hnorm_neg, hnorm_pos, one_mul]

/-- The Lorentzian conserved invariant `|\alpha|^2 - |\beta|^2` is bounded in magnitude by
`waveEnergy`. -/
theorem waveEnergy_ge_abs_lorentzNorm (w : Fin 2 → ℂ) :
    |‖w 0‖ ^ 2 - ‖w 1‖ ^ 2| ≤ waveEnergy w := by
  rw [waveEnergy_def, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]

/-- Stroboscopic exponential energy amplification (`\eqref{eig_growth}`, `\eqref{eq:energy}`):
if `M v_1 = \lambda_1 v_1` and `M v_2 = \lambda_2 v_2` with `v_1 \ne 0`, `A \ne 0`,
`\|\lambda_1\| > 1`, and `\|\lambda_2\| < 1`, then along `w_j = M^j (A v_1 + B v_2)` the wave energy
satisfies `E(w_j) / (\|A\|^2 E(v_1) \exp(2 \log(\|\lambda_1\|) j)) \to 1` as `j \to \infty`. -/
theorem waveEnergy_eigenpair_pow_tendsto (M : Matrix (Fin 2) (Fin 2) ℂ)
    {lam₁ lam₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ} (hv₁ : M.mulVec v₁ = lam₁ • v₁)
    (hv₂ : M.mulVec v₂ = lam₂ • v₂) (hv₁_ne : v₁ ≠ 0) (hlam₁ : 1 < ‖lam₁‖)
    (hlam₂ : ‖lam₂‖ < 1) {A : ℂ} (hA : A ≠ 0) (B : ℂ) :
    Tendsto
      (fun j : ℕ ↦
        waveEnergy ((M ^ j).mulVec (A • v₁ + B • v₂)) /
          (‖A‖ ^ 2 * waveEnergy v₁ * Real.exp (2 * Real.log ‖lam₁‖ * (j : ℝ))))
      atTop (nhds 1) := by
  have hlam₁_pos : 0 < ‖lam₁‖ := zero_lt_one.trans hlam₁
  have hlam₁_ne : lam₁ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hlam₁_pos)
  have hq_lt : ‖lam₂ / lam₁‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one hlam₁_pos).mpr (lt_trans hlam₂ hlam₁)
  have hq_pow : Tendsto (fun j : ℕ ↦ (lam₂ / lam₁) ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_lt
  let u₁ : Fin 2 → ℂ := A • v₁
  let u₂ : Fin 2 → ℂ := B • v₂
  have hu₁_energy_pos : 0 < waveEnergy u₁ := by
    have hu₁_ne : u₁ ≠ 0 := smul_ne_zero hA hv₁_ne
    exact lt_of_le_of_ne (waveEnergy_nonneg u₁)
      (Ne.symm ((waveEnergy_eq_zero_iff u₁).not.mpr hu₁_ne))
  have hvec_tendsto : Tendsto (fun j : ℕ ↦ u₁ + (lam₂ / lam₁) ^ j • u₂) atTop (nhds u₁) := by
    have hsmul : Tendsto (fun j : ℕ ↦ (lam₂ / lam₁) ^ j • u₂) atTop (nhds ((0 : ℂ) • u₂)) :=
      hq_pow.smul_const u₂
    rw [zero_smul] at hsmul
    simpa using tendsto_const_nhds.add hsmul
  have henergy_cont : Continuous waveEnergy := by
    unfold waveEnergy
    fun_prop
  have henergy_tendsto :
      Tendsto (fun j : ℕ ↦ waveEnergy (u₁ + (lam₂ / lam₁) ^ j • u₂) / waveEnergy u₁)
        atTop (nhds 1) := by
    have hlim := (henergy_cont.tendsto u₁).comp hvec_tendsto
    simpa [div_self (ne_of_gt hu₁_energy_pos)] using hlim.div_const (waveEnergy u₁)
  refine henergy_tendsto.congr fun j ↦ ?_
  have hwj : (M ^ j).mulVec (A • v₁ + B • v₂) =
      (lam₁ ^ j) • (u₁ + (lam₂ / lam₁) ^ j • u₂) := by
    rw [matrix_pow_mulVec_eigenpair_combination M hv₁ hv₂ A B j]
    ext i
    simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_pow]
    have hpow_ne : lam₁ ^ j ≠ 0 := pow_ne_zero j hlam₁_ne
    field_simp [hpow_ne]
  have hexp_eq :
      ‖lam₁ ^ j‖ ^ 2 = Real.exp (2 * Real.log ‖lam₁‖ * (j : ℝ)) := by
    calc
      ‖lam₁ ^ j‖ ^ 2 = (‖lam₁‖ ^ j) ^ 2 := by rw [norm_pow]
      _ = (Real.exp (Real.log ‖lam₁‖) ^ j) ^ 2 := by rw [Real.exp_log hlam₁_pos]
      _ = Real.exp (2 * Real.log ‖lam₁‖ * (j : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  rw [hwj, waveEnergy_smul (lam₁ ^ j), hexp_eq]
  have hu₁_eq : waveEnergy u₁ = ‖A‖ ^ 2 * waveEnergy v₁ := waveEnergy_smul A v₁
  rw [hu₁_eq]
  have hden_ne : ‖A‖ ^ 2 * waveEnergy v₁ ≠ 0 := by
    rw [← hu₁_eq]
    exact ne_of_gt hu₁_energy_pos
  have hexp_ne : Real.exp (2 * Real.log ‖lam₁‖ * (j : ℝ)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hden_ne, hexp_ne]

/-! ### Hyperbolic Eigenvalue Formula and Supercell Growth Rate -/

/-- Larger eigenvalue modulus `\lambda = (|x| + \sqrt{x^2 - 4}) / 2` of a unit-determinant
real-trace `2 × 2` matrix with trace `x` (`|x| > 2`). -/
noncomputable def maxEigenvalueNorm (x : ℝ) : ℝ :=
  (|x| + Real.sqrt (x ^ 2 - 4)) / 2

/-- Definitional unfolding of `maxEigenvalueNorm`. -/
lemma maxEigenvalueNorm_def (x : ℝ) :
    maxEigenvalueNorm x = (|x| + Real.sqrt (x ^ 2 - 4)) / 2 := by
  simp [maxEigenvalueNorm]

/-- In any `$k$` gap (`|x| > 2`), `maxEigenvalueNorm x > 1`. -/
theorem one_lt_maxEigenvalueNorm_of_two_lt_abs {x : ℝ} (hx : 2 < |x|) :
    1 < maxEigenvalueNorm x := by
  rw [maxEigenvalueNorm_def]
  have hs : 0 < Real.sqrt (x ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith [sq_abs x])
  linarith

/-- In any `$k$` gap (`|x| > 2`), `maxEigenvalueNorm x > 0`. -/
lemma maxEigenvalueNorm_pos_of_two_lt_abs {x : ℝ} (hx : 2 < |x|) :
    0 < maxEigenvalueNorm x :=
  zero_lt_one.trans (one_lt_maxEigenvalueNorm_of_two_lt_abs hx)

/-- Two-sided sandwich `|x| / 2 < maxEigenvalueNorm x < |x|` for `|x| > 2`. -/
theorem half_abs_lt_maxEigenvalueNorm_and_lt_abs {x : ℝ} (hx : 2 < |x|) :
    |x| / 2 < maxEigenvalueNorm x ∧ maxEigenvalueNorm x < |x| := by
  rw [maxEigenvalueNorm_def]
  have hs_pos : 0 < Real.sqrt (x ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith [sq_abs x])
  have hs_sq : Real.sqrt (x ^ 2 - 4) ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith [sq_abs x])
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0] at hx
    norm_num at hx
  have hs_lt : Real.sqrt (x ^ 2 - 4) < |x| := by
    nlinarith [sq_abs x, abs_pos.mpr hx_ne]
  exact ⟨by linarith, by linarith⟩

/-- Reciprocal trace identity `|x| = \lambda + 1/\lambda` (`main.tex:217`). -/
theorem maxEigenvalueNorm_add_inv_eq_abs {x : ℝ} (hx : 2 < |x|) :
    maxEigenvalueNorm x + (maxEigenvalueNorm x)⁻¹ = |x| := by
  have hpos := maxEigenvalueNorm_pos_of_two_lt_abs hx
  have hne : maxEigenvalueNorm x ≠ 0 := ne_of_gt hpos
  have hs_sq : Real.sqrt (x ^ 2 - 4) ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith [sq_abs x])
  have hquad : maxEigenvalueNorm x ^ 2 - |x| * maxEigenvalueNorm x + 1 = 0 := by
    rw [maxEigenvalueNorm_def]
    linear_combination hs_sq / 4 - (sq_abs x) / 4
  field_simp [hne]
  linarith

/-- For any `M \in SU(1,1)` in a `$k$` gap with eigenvalues `\lambda_1, \lambda_2`
(`\lambda_1 \lambda_2 = \det M`, `\lambda_1 + \lambda_2 = \mathrm{tr} M`),
`\max(\|\lambda_1\|, \|\lambda_2\|) = \maxEigenvalueNorm(\mathrm{Re}(\mathrm{tr} M))`. -/
theorem max_eigenpair_norm_eq_maxEigenvalueNorm {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hgap : InKGap M) {lam₁ lam₂ : ℂ}
    (hprod : lam₁ * lam₂ = M.det) (hsum : lam₁ + lam₂ = M.trace) :
    max ‖lam₁‖ ‖lam₂‖ = maxEigenvalueNorm M.trace.re := by
  have hdet : lam₁ * lam₂ = 1 := by rwa [isSU11_det_eq_one hM] at hprod
  have htr : lam₁ + lam₂ = (M.trace.re : ℂ) := by rwa [isSU11_trace_eq_re hM] at hsum
  rw [inKGap_def] at hgap
  set x := M.trace.re
  let s := Real.sqrt (x ^ 2 - 4)
  have hs_sq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith [sq_abs x])
  let r₁ : ℝ := (x + s) / 2
  let r₂ : ℝ := (x - s) / 2
  have hfact : (lam₁ - (r₁ : ℂ)) * (lam₁ - (r₂ : ℂ)) = 0 := by
    have hlam₂ : lam₂ = (x : ℂ) - lam₁ := eq_sub_of_add_eq' htr
    rw [hlam₂] at hdet
    have hs_sq_c : (s : ℂ) ^ 2 = (x : ℂ) ^ 2 - 4 := by exact_mod_cast hs_sq
    dsimp [r₁, r₂]
    push_cast
    linear_combination -hdet - hs_sq_c / 4
  have hr_pair : (lam₁ = (r₁ : ℂ) ∧ lam₂ = (r₂ : ℂ)) ∨ (lam₁ = (r₂ : ℂ) ∧ lam₂ = (r₁ : ℂ)) := by
    rcases mul_eq_zero.mp hfact with h1 | h2
    · have hl1 : lam₁ = (r₁ : ℂ) := sub_eq_zero.mp h1
      refine Or.inl ⟨hl1, ?_⟩
      dsimp [r₁, r₂] at hl1 ⊢
      push_cast at hl1 ⊢
      linear_combination htr - hl1
    · have hl1 : lam₁ = (r₂ : ℂ) := sub_eq_zero.mp h2
      refine Or.inr ⟨hl1, ?_⟩
      dsimp [r₁, r₂] at hl1 ⊢
      push_cast at hl1 ⊢
      linear_combination htr - hl1
  have hr_max : max |r₁| |r₂| = maxEigenvalueNorm x := by
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_abs x])
    rw [maxEigenvalueNorm_def]
    by_cases hx_pos : 0 ≤ x
    · have hx_gt : 2 < x := by rwa [abs_of_nonneg hx_pos] at hgap
      have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
      have hr2_pos : 0 < r₂ := by
        dsimp [r₂]
        have : s < x := by nlinarith
        linarith
      rw [abs_of_pos hr1_pos, abs_of_pos hr2_pos, abs_of_nonneg hx_pos]
      dsimp [r₁, r₂, s]
      exact max_eq_left (by linarith)
    · push Not at hx_pos
      have hx_lt : x < -2 := by
        rw [abs_of_neg hx_pos] at hgap
        linarith
      have hr1_neg : r₁ < 0 := by
        dsimp [r₁]
        have : s < -x := by nlinarith
        linarith
      have hr2_neg : r₂ < 0 := by dsimp [r₂]; linarith
      have hr2_le_r1 : r₂ ≤ r₁ := by dsimp [r₁, r₂]; linarith
      rw [abs_of_neg hr1_neg, abs_of_neg hr2_neg, abs_of_neg hx_pos,
        max_eq_right (neg_le_neg hr2_le_r1)]
      dsimp [r₂]
      ring
  rcases hr_pair with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
  · rw [hl1, hl2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hr_max
  · rw [hl1, hl2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      max_comm]
    exact hr_max

/-- Supercell exponential growth rate `r_n = \log(\lambda_{\mathcal{F}_n}) / \mathbb{F}_n`
(`main.tex:217-220`). -/
noncomputable def supercellGrowthRate (M_A M_B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : ℝ :=
  Real.log (maxEigenvalueNorm (fibTrace M_A M_B n)) / (fibLen n : ℝ)

/-! ### Golden-Ratio Convergence of Supercell Growth Rates -/

private lemma abs_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t)| ≤ 2 * t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hlog_nonpos : Real.log (1 - t) ≤ 0 := Real.log_nonpos (le_of_lt h1t_pos) (by linarith)
  rw [abs_of_nonpos hlog_nonpos]
  have hexp_le : Real.exp (-2 * t) ≤ 1 - t := by
    have hmul1 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have hadd : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hprod : 1 ≤ (1 - t) * Real.exp (2 * t) :=
      le_trans hmul1 (mul_le_mul_of_nonneg_left hadd (le_of_lt h1t_pos))
    have hneg : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) ≤ (1 - t) * Real.exp (2 * t) := by
      linarith
    exact le_of_mul_le_mul_right hcancel (Real.exp_pos (2 * t))
  have hlog_ge : -2 * t ≤ Real.log (1 - t) := (Real.le_log_iff_exp_le h1t_pos).mpr hexp_le
  linarith

private lemma abs_log_one_add_le {t : ℝ} (ht0 : 0 ≤ t) :
    |Real.log (1 + t)| ≤ t := by
  have h1t_pos : 0 < 1 + t := by linarith
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hle : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  exact (Real.log_le_iff_le_exp h1t_pos).mpr hle

/-- Golden-ratio linear recurrence asymptotics: if `M : ℕ → ℝ` satisfies
`|M(n + 2) - M(n + 1) - M(n)| ≤ C` for all `n`, then `M n / \varphi^n` converges to a finite
limit as `n \to \infty`. -/
private lemma exists_tendsto_div_goldenRatio_pow {M : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrec : ∀ n : ℕ, |M (n + 2) - M (n + 1) - M n| ≤ C) :
    ∃ A : ℝ, Tendsto (fun n : ℕ ↦ M n / Real.goldenRatio ^ n) atTop (nhds A) := by
  set φ := Real.goldenRatio
  set ψ := Real.goldenConj
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hψ_lt1 : |ψ| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  let Q : ℕ → ℝ := fun n ↦ M (n + 1) - ψ * M n
  let P : ℕ → ℝ := fun n ↦ M (n + 1) - φ * M n
  have hQ_step : ∀ n : ℕ, Q (n + 1) - φ * Q n = M (n + 2) - M (n + 1) - M n := by
    intro n
    dsimp [Q]
    have hsum : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
    have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    linear_combination -(M (n + 1)) * hsum + (M n) * hmul
  have hP_step : ∀ n : ℕ, P (n + 1) - ψ * P n = M (n + 2) - M (n + 1) - M n := by
    intro n
    dsimp [P]
    have hsum : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
    have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    linear_combination -(M (n + 1)) * hsum + (M n) * hmul
  have hP_bound : ∀ n : ℕ, |P n| ≤ |P 0| + C / (1 - |ψ|) := by
    have hden_pos : 0 < 1 - |ψ| := by linarith
    have h1 : ∀ n : ℕ, |P n| ≤ |P 0| * |ψ| ^ n + C * ∑ i ∈ Finset.range n, |ψ| ^ i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have htri : |P (n + 1)| ≤ |ψ| * |P n| + C := by
          have heq : P (n + 1) = ψ * P n + (M (n + 2) - M (n + 1) - M n) := by
            linarith [hP_step n]
          rw [heq]
          calc
            |ψ * P n + (M (n + 2) - M (n + 1) - M n)|
              ≤ |ψ * P n| + |M (n + 2) - M (n + 1) - M n| := abs_add_le _ _
            _ ≤ |ψ| * |P n| + C := by rw [abs_mul]; gcongr; exact hrec n
        have hsum_eq :
            |ψ| * (C * ∑ i ∈ Finset.range n, |ψ| ^ i) =
              C * ∑ i ∈ Finset.range n, |ψ| ^ (i + 1) := by
          have h1 : |ψ| * (C * ∑ i ∈ Finset.range n, |ψ| ^ i) =
              C * (|ψ| * ∑ i ∈ Finset.range n, |ψ| ^ i) := by ring
          rw [h1, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
          rw [pow_succ']
        rw [Finset.sum_range_succ']
        calc
          |P (n + 1)| ≤ |ψ| * |P n| + C := htri
          _ ≤ |ψ| * (|P 0| * |ψ| ^ n + C * ∑ i ∈ Finset.range n, |ψ| ^ i) + C := by gcongr
          _ = |P 0| * |ψ| ^ (n + 1) +
                C * ((∑ i ∈ Finset.range n, |ψ| ^ (i + 1)) + |ψ| ^ 0) := by
            simp only [pow_zero]
            rw [pow_succ' |ψ| n, mul_add, hsum_eq]
            ring
    intro n
    have hgeom : ∑ i ∈ Finset.range n, |ψ| ^ i ≤ 1 / (1 - |ψ|) := by
      rw [geom_sum_eq (ne_of_lt hψ_lt1), ← neg_div_neg_eq]
      have hnum_le : -(|ψ| ^ n - 1) ≤ 1 := by
        linarith [pow_nonneg (abs_nonneg ψ) n]
      have hden_eq : -(|ψ| - 1) = 1 - |ψ| := by ring
      rw [hden_eq]
      exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
    have hpow_le : |ψ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg ψ) (le_of_lt hψ_lt1)
    calc
      |P n| ≤ |P 0| * |ψ| ^ n + C * ∑ i ∈ Finset.range n, |ψ| ^ i := h1 n
      _ ≤ |P 0| * 1 + C * (1 / (1 - |ψ|)) := by gcongr
      _ = |P 0| + C / (1 - |ψ|) := by ring
  let B : ℝ := |P 0| + C / (1 - |ψ|)
  have hinv_lt : |1 / φ| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hφ_pos)]
    exact (div_lt_one hφ_pos).mpr hφ_gt1
  have hP_div_tendsto : Tendsto (fun n : ℕ ↦ P n / φ ^ n) atTop (nhds 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ B * (1 / φ) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hφ_pos n), one_div, inv_pow,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hP_bound n) (pow_nonneg (le_of_lt hφ_pos) n)
  have hQ_cauchy : CauchySeq (fun n : ℕ ↦ Q n / φ ^ n) := by
    refine cauchySeq_of_le_geometric (1 / φ) (C / φ) ((div_lt_one hφ_pos).mpr hφ_gt1) fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    have hdiff : Q (n + 1) / φ ^ (n + 1) - Q n / φ ^ n =
        (Q (n + 1) - φ * Q n) / φ ^ (n + 1) := by
      have hφ_ne : φ ≠ 0 := ne_of_gt hφ_pos
      rw [pow_succ']
      field_simp [hφ_ne]
    rw [hdiff, hQ_step n, abs_div, abs_of_pos (pow_pos hφ_pos (n + 1)), pow_succ', one_div,
      inv_pow, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hrec n) (le_of_lt hφ_pos))
      (pow_nonneg (le_of_lt hφ_pos) n)
  obtain ⟨L_Q, hQ_tendsto⟩ := cauchySeq_tendsto_of_complete hQ_cauchy
  have hdiff_tendsto :
      Tendsto (fun n : ℕ ↦ (Q n / φ ^ n - P n / φ ^ n) / (φ - ψ)) atTop (nhds (L_Q / (φ - ψ))) := by
    simpa using (hQ_tendsto.sub hP_div_tendsto).div_const (φ - ψ)
  refine ⟨L_Q / (φ - ψ), hdiff_tendsto.congr fun n ↦ ?_⟩
  have hφψ_ne : φ - ψ ≠ 0 := by
    rw [Real.goldenRatio_sub_goldenConj]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hnum : Q n / φ ^ n - P n / φ ^ n = (φ - ψ) * (M n / φ ^ n) := by
    dsimp [Q, P]
    ring
  rw [hnum, mul_div_cancel_left₀ _ hφψ_ne]

private lemma goldenRatio_pow_le_fib_add_two (n : ℕ) :
    Real.goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [pow_one]
      have h2 : (Nat.fib 3 : ℝ) = 2 := by norm_num
      linarith [Real.goldenRatio_lt_two]
    | m + 2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have hsq :
          Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        calc
          Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by ring
      have hfib : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      linarith

private lemma tendsto_fibLen_div_goldenRatio_pow :
    ∃ B_F : ℝ, 0 < B_F ∧
      Tendsto (fun n : ℕ ↦ (fibLen n : ℝ) / Real.goldenRatio ^ n) atTop (nhds B_F) := by
  obtain ⟨B_F, hlim⟩ := exists_tendsto_div_goldenRatio_pow (M := fun n ↦ (fibLen n : ℝ))
    zero_le_one fun n ↦ by
      have hrec : (fibLen (n + 2) : ℝ) = (fibLen n : ℝ) + (fibLen (n + 1) : ℝ) := by
        exact_mod_cast fibLen_add_two n
      have h0 : (fibLen (n + 2) : ℝ) - (fibLen (n + 1) : ℝ) - (fibLen n : ℝ) = 0 := by linarith
      rw [h0, abs_zero]
      exact zero_le_one
  have hlower : ∀ n : ℕ, 1 / 2 ≤ (fibLen n : ℝ) / Real.goldenRatio ^ n := by
    intro n
    have hpow_pos : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
    have hfib_le : (Nat.fib (n + 2) : ℝ) ≤ 2 * (fibLen n : ℝ) := by
      have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have h2 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
      have h3 : (Nat.fib (n + 2) : ℝ) ≤ 2 * (Nat.fib (n + 1) : ℝ) := by exact_mod_cast (by omega)
      simpa [fibLen_def] using h3
    have hpow_le : Real.goldenRatio ^ n ≤ 2 * (fibLen n : ℝ) :=
      le_trans (goldenRatio_pow_le_fib_add_two n) hfib_le
    rw [div_le_div_iff₀ (by norm_num) hpow_pos]
    linarith
  have hB_ge : 1 / 2 ≤ B_F := ge_of_tendsto' hlim hlower
  exact ⟨B_F, by linarith, hlim⟩

/-- **Supercell growth rate convergence (`\eqref{219}`, `main.tex:217-221`)**: for any
`M_A, M_B \in SU(1,1)` in the super `$k$`-gap escape regime
(`2 < |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_{k+1}})|`,
`2 < |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_{k+2}})|`, and
`|\mathrm{tr}(\mathcal{M}_{\mathcal{F}_k})| \le |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_{k+2}})|`),
the supercell growth rates `r_n = \log(\lambda_{\mathcal{F}_n}) / \mathbb{F}_n` converge to a
finite strictly positive limit `R \in (0, \infty)`, and
`r_n - \log |\mathrm{tr}(\mathcal{M}_{\mathcal{F}_n})| / \mathbb{F}_n \to 0` as `n \to \infty`. -/
theorem tendsto_supercellGrowthRate_of_escape_regime {M_A M_B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsSU11 M_A) (hB : IsSU11 M_B) {k : ℕ}
    (hk1 : InKGap (fibTransferMatrix M_A M_B (k + 1)))
    (hk2 : InKGap (fibTransferMatrix M_A M_B (k + 2)))
    (hle : |fibTrace M_A M_B k| ≤ |fibTrace M_A M_B (k + 2)|) :
    ∃ R : ℝ, 0 < R ∧
      Tendsto (supercellGrowthRate M_A M_B) atTop (nhds R) ∧
      Tendsto
        (fun n : ℕ ↦
          supercellGrowthRate M_A M_B n - Real.log |fibTrace M_A M_B n| / (fibLen n : ℝ))
        atTop (nhds 0) := by
  rw [inKGap_fibTransferMatrix_iff] at hk1 hk2
  have hpers := fibTrace_escape_persistence hA hB hk1 hk2 hle
  let y : ℕ → ℝ := fun n ↦ |fibTrace M_A M_B (k + 1 + n)|
  have hy_gt2 : ∀ n : ℕ, 2 < y n := fun n ↦ (hpers n).1
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦ by linarith [hy_gt2 n]
  have hy_mono2 : ∀ n ≥ 1, y n < y (n + 1) := by
    intro n hn
    have hlt := (hpers (n + 1)).2 (by omega)
    simpa only [y, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlt
  have hy_le_two : ∀ n : ℕ, y n ≤ y (n + 2) := by
    intro n
    cases n with
    | zero =>
      have hrec0 := fibTrace_add_three hA hB k
      have htri0 : |fibTrace M_A M_B (k + 2)| * |fibTrace M_A M_B (k + 1)| -
          |fibTrace M_A M_B k| ≤ |fibTrace M_A M_B (k + 3)| := by
        rw [hrec0, ← abs_mul]
        linarith [abs_sub_abs_le_abs_sub
          (fibTrace M_A M_B (k + 2) * fibTrace M_A M_B (k + 1)) (fibTrace M_A M_B k)]
      have h02 : y 0 < y 2 := by
        dsimp [y]
        rw [show k + 1 + 0 = k + 1 by omega, show k + 1 + 2 = k + 3 by omega]
        by_cases hcmp : |fibTrace M_A M_B (k + 1)| ≤ |fibTrace M_A M_B (k + 2)|
        · have h23 : |fibTrace M_A M_B (k + 2)| < |fibTrace M_A M_B (k + 3)| := by
            simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
              (hpers 2).2 (le_refl 2)
          linarith
        · push Not at hcmp
          nlinarith
      linarith
    | succ m =>
      exact le_of_lt (lt_trans (hy_mono2 (m + 1) (by omega)) (hy_mono2 (m + 2) (by omega)))
  have hy_rec_bounds : ∀ n : ℕ,
      y (n + 2) * y (n + 1) - y n ≤ y (n + 3) ∧
        y (n + 3) ≤ y (n + 2) * y (n + 1) + y n := by
    intro n
    have hrec := fibTrace_add_three hA hB (k + 1 + n)
    dsimp [y]
    rw [show k + 1 + (n + 3) = (k + 1 + n) + 3 by omega,
      show k + 1 + (n + 2) = (k + 1 + n) + 2 by omega,
      show k + 1 + (n + 1) = (k + 1 + n) + 1 by omega, hrec]
    constructor
    · rw [← abs_mul]
      linarith [abs_sub_abs_le_abs_sub
        (fibTrace M_A M_B ((k + 1 + n) + 2) * fibTrace M_A M_B ((k + 1 + n) + 1))
        (fibTrace M_A M_B (k + 1 + n))]
    · rw [← abs_mul]
      simpa using abs_sub_le
        (fibTrace M_A M_B ((k + 1 + n) + 2) * fibTrace M_A M_B ((k + 1 + n) + 1)) 0
        (fibTrace M_A M_B (k + 1 + n))
  have hlog_err : ∀ n : ℕ,
      |Real.log (y (n + 3)) - Real.log (y (n + 2)) - Real.log (y (n + 1))| ≤
        2 / y (n + 1) := by
    intro n
    let t : ℝ := y n / (y (n + 2) * y (n + 1))
    have hp1 : 0 < y (n + 1) := hy_pos (n + 1)
    have hp2 : 0 < y (n + 2) := hy_pos (n + 2)
    have hp3 : 0 < y (n + 3) := hy_pos (n + 3)
    have hprod_pos : 0 < y (n + 2) * y (n + 1) := mul_pos hp2 hp1
    have ht_pos : 0 < t := div_pos (hy_pos n) hprod_pos
    have ht_le_inv : t ≤ 1 / y (n + 1) := by
      dsimp [t]
      rw [div_le_div_iff₀ hprod_pos hp1]
      nlinarith [hy_le_two n]
    have ht_le_half : t ≤ 1 / 2 := by
      have : 1 / y (n + 1) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (le_of_lt (hy_gt2 (n + 1)))
      linarith
    have hratio_lo : 1 - t ≤ y (n + 3) / (y (n + 2) * y (n + 1)) := by
      dsimp [t]
      rw [one_sub_div (ne_of_gt hprod_pos)]
      exact div_le_div_of_nonneg_right (hy_rec_bounds n).1 (le_of_lt hprod_pos)
    have hratio_hi : y (n + 3) / (y (n + 2) * y (n + 1)) ≤ 1 + t := by
      dsimp [t]
      rw [one_add_div (ne_of_gt hprod_pos)]
      exact div_le_div_of_nonneg_right (hy_rec_bounds n).2 (le_of_lt hprod_pos)
    have hratio_pos : 0 < y (n + 3) / (y (n + 2) * y (n + 1)) := div_pos hp3 hprod_pos
    have h1t_pos : 0 < 1 - t := by linarith
    have hlog_eq :
        Real.log (y (n + 3)) - Real.log (y (n + 2)) - Real.log (y (n + 1)) =
          Real.log (y (n + 3) / (y (n + 2) * y (n + 1))) := by
      rw [Real.log_div (ne_of_gt hp3) (ne_of_gt hprod_pos),
        Real.log_mul (ne_of_gt hp2) (ne_of_gt hp1)]
      ring
    rw [hlog_eq, abs_le]
    have hlog_lo : -2 * t ≤ Real.log (y (n + 3) / (y (n + 2) * y (n + 1))) := by
      have h1 := Real.log_le_log h1t_pos hratio_lo
      have h2 := abs_log_one_sub_le (le_of_lt ht_pos) ht_le_half
      rw [abs_le] at h2
      linarith
    have hlog_hi : Real.log (y (n + 3) / (y (n + 2) * y (n + 1))) ≤ 2 * t := by
      have h1 := Real.log_le_log hratio_pos hratio_hi
      have h2 := abs_log_one_add_le (le_of_lt ht_pos)
      rw [abs_le] at h2
      linarith
    have h2t : 2 * t ≤ 2 / y (n + 1) := by
      calc
        2 * t ≤ 2 * (1 / y (n + 1)) := mul_le_mul_of_nonneg_left ht_le_inv zero_le_two
        _ = 2 / y (n + 1) := by ring
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c_L, hL_shift⟩ := exists_tendsto_div_goldenRatio_pow
    (M := fun n ↦ Real.log (y (n + 1))) zero_le_one fun n ↦ by
      have h1 := hlog_err n
      have h2 : 2 / y (n + 1) ≤ 1 := by
        rw [div_le_one (hy_pos (n + 1))]
        linarith [hy_gt2 (n + 1)]
      linarith
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_ne : Real.goldenRatio ≠ 0 := ne_of_gt hφ_pos
  have hL_y : Tendsto (fun n : ℕ ↦ Real.log (y n) / Real.goldenRatio ^ n) atTop
      (nhds (c_L / Real.goldenRatio)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hdiv : Tendsto
        (fun n : ℕ ↦ (Real.log (y (n + 1)) / Real.goldenRatio ^ n) / Real.goldenRatio)
        atTop (nhds (c_L / Real.goldenRatio)) :=
      hL_shift.div_const Real.goldenRatio
    refine hdiv.congr fun n ↦ ?_
    conv_rhs => rw [pow_succ, div_mul_eq_div_div]
  have hy_geom : ∀ j : ℕ, (y 1 - 1) ^ j * y 2 ≤ y (j + 2) := by
    let α : ℝ := y 1 - 1
    have hα_pos : 0 < α := by dsimp [α]; linarith [hy_gt2 1]
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : α * y (j + 2) ≤ y (j + 3) := by
        have hlo := (hy_rec_bounds j).1
        have hle2 : y j ≤ y (j + 2) := hy_le_two j
        have hy1_ge : y 1 ≤ y (j + 1) := by
          clear ih hlo hle2
          induction j with
          | zero => exact le_refl _
          | succ m ihm => exact le_trans ihm (le_of_lt (hy_mono2 (m + 1) (by omega)))
        have hp2 : 0 < y (j + 2) := hy_pos (j + 2)
        dsimp [α]
        nlinarith
      calc
        (y 1 - 1) ^ (j + 1) * y 2
          = α * ((y 1 - 1) ^ j * y 2) := by dsimp [α]; ring
        _ ≤ α * y (j + 2) := mul_le_mul_of_nonneg_left ih (le_of_lt hα_pos)
        _ ≤ y (j + 3) := hstep
  have hy_tendsto_atTop : Tendsto y atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 2]
    have hα_gt1 : 1 < y 1 - 1 := by linarith [hy_gt2 1]
    have hpow_atTop : Tendsto (fun j : ℕ ↦ (y 1 - 1) ^ j * y 2) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hα_gt1).atTop_mul_const (hy_pos 2)
    exact tendsto_atTop_mono hy_geom hpow_atTop
  have hlog_y_atTop : Tendsto (fun n : ℕ ↦ Real.log (y n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hy_tendsto_atTop
  have hev_big : ∀ᶠ n in atTop, 8 ≤ y n ∧ 2 ≤ Real.log (y n) :=
    (hy_tendsto_atTop.eventually_ge_atTop 8).and (hlog_y_atTop.eventually_ge_atTop 2)
  rw [Filter.eventually_atTop] at hev_big
  obtain ⟨m₀', hm₀'⟩ := hev_big
  let m₀ : ℕ := m₀' + 1
  have hm₀ : ∀ b : ℕ, m₀ ≤ b → 8 ≤ y b ∧ 2 ≤ Real.log (y b) := fun b hb ↦ hm₀' b (by omega)
  have hfib_lower : ∀ j : ℕ, 1 + (Nat.fib (j + 1) : ℝ) ≤ Real.log (y (m₀ + j)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      match j with
      | 0 =>
        have h2 := (hm₀ m₀ (le_refl m₀)).2
        have hfib1 : (Nat.fib 1 : ℝ) = 1 := by norm_num
        simp only [Nat.add_zero]
        linarith
      | 1 =>
        have h2 := (hm₀ (m₀ + 1) (by omega)).2
        have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num
        linarith
      | r + 2 =>
        have ih0 := ih r (by omega)
        have ih1 := ih (r + 1) (by omega)
        have herr := hlog_err (m₀' + r)
        rw [abs_le] at herr
        have hy_ge8 : 8 ≤ y (m₀' + r + 1) := (hm₀ (m₀' + r + 1) (by dsimp [m₀]; omega)).1
        have h2y_le : 2 / y (m₀' + r + 1) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (hy_pos (m₀' + r + 1)) (by norm_num)]
          linarith
        have hfib_rec : (Nat.fib (r + 3) : ℝ) = (Nat.fib (r + 1) : ℝ) + (Nat.fib (r + 2) : ℝ) := by
          exact_mod_cast Nat.fib_add_two
        have hid0 : m₀' + r + 1 = m₀ + r := by dsimp [m₀]; omega
        have hid1 : m₀' + r + 2 = m₀ + (r + 1) := by dsimp [m₀]; omega
        have hid2 : m₀' + r + 3 = m₀ + (r + 2) := by dsimp [m₀]; omega
        rw [hid0, hid1, hid2] at herr
        rw [hid0] at h2y_le
        linarith [herr.1]
  have hcL_pos : 0 < c_L / Real.goldenRatio := by
    have hsub : Tendsto (fun j : ℕ ↦ Real.log (y (m₀ + j)) / Real.goldenRatio ^ (m₀ + j))
        atTop (nhds (c_L / Real.goldenRatio)) :=
      hL_y.comp ((tendsto_add_atTop_nat m₀).congr (fun j ↦ Nat.add_comm j m₀))
    have hlow_j : ∀ j : ℕ, (1 / 2) / Real.goldenRatio ^ m₀ ≤
        Real.log (y (m₀ + j)) / Real.goldenRatio ^ (m₀ + j) := by
      intro j
      have hpow_j := goldenRatio_pow_le_fib_add_two j
      have hfib_le : (Nat.fib (j + 2) : ℝ) ≤ 2 * (Nat.fib (j + 1) : ℝ) := by
        have h1 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
        have h2 : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (Nat.le_succ j)
        exact_mod_cast (by omega : Nat.fib (j + 2) ≤ 2 * Nat.fib (j + 1))
      have hnum : (1 / 2) * Real.goldenRatio ^ j ≤ Real.log (y (m₀ + j)) := by
        linarith [hfib_lower j]
      have hdiv_j : 1 / 2 ≤ Real.log (y (j + m₀)) / Real.goldenRatio ^ j := by
        rw [le_div_iff₀ (pow_pos hφ_pos j)]
        simpa [Nat.add_comm] using hnum
      conv_rhs => rw [show m₀ + j = j + m₀ by omega, pow_add, ← div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hφ_pos m₀]
    have hge := ge_of_tendsto' hsub hlow_j
    have hpos_lb : 0 < (1 / 2) / Real.goldenRatio ^ m₀ := by positivity
    linarith
  have hlog_full : Tendsto (fun n : ℕ ↦ Real.log |fibTrace M_A M_B n| / Real.goldenRatio ^ n)
      atTop (nhds ((c_L / Real.goldenRatio) / Real.goldenRatio ^ (k + 1))) := by
    rw [← tendsto_add_atTop_iff_nat (k + 1)]
    have hdiv : Tendsto
        (fun n : ℕ ↦ (Real.log (y n) / Real.goldenRatio ^ n) / Real.goldenRatio ^ (k + 1))
        atTop (nhds ((c_L / Real.goldenRatio) / Real.goldenRatio ^ (k + 1))) :=
      hL_y.div_const _
    refine hdiv.congr fun n ↦ ?_
    dsimp [y]
    rw [show k + 1 + n = n + (k + 1) by omega, div_div, ← pow_add]
  obtain ⟨B_F, hBF_pos, hfib_lim⟩ := tendsto_fibLen_div_goldenRatio_pow
  let R : ℝ := ((c_L / Real.goldenRatio) / Real.goldenRatio ^ (k + 1)) / B_F
  have hR_pos : 0 < R := div_pos (div_pos hcL_pos (pow_pos hφ_pos (k + 1))) hBF_pos
  have hlog_div_fib : Tendsto (fun n : ℕ ↦ Real.log |fibTrace M_A M_B n| / (fibLen n : ℝ))
      atTop (nhds R) := by
    have hquot := hlog_full.div hfib_lim (ne_of_gt hBF_pos)
    refine hquot.congr' ?_
    filter_upwards with n
    have hφn_ne : Real.goldenRatio ^ n ≠ 0 := pow_ne_zero n hφ_ne
    have hfn_ne : (fibLen n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (fibLen_pos n))
    simp only [Pi.div_apply]
    field_simp [hφn_ne, hfn_ne]
  have hfib_atTop : Tendsto (fun n : ℕ ↦ (fibLen n : ℝ)) atTop atTop := by
    have hle : ∀ n : ℕ, n ≤ fibLen n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        match n with
        | 0 => simp
        | 1 => simp
        | m + 2 =>
          have h2 := ih (m + 1) (by omega)
          have hrec := fibLen_add_two m
          have hpos := fibLen_pos m
          omega
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast hle n
  have hlog2_zero : Tendsto (fun n : ℕ ↦ Real.log 2 / (fibLen n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hfib_atTop
  have hdiff_zero :
      Tendsto
        (fun n : ℕ ↦
          supercellGrowthRate M_A M_B n - Real.log |fibTrace M_A M_B n| / (fibLen n : ℝ))
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlog2_zero.neg)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hx_gt2 : 2 < |fibTrace M_A M_B (k + 1 + d)| := hy_gt2 d
      have hhalf := (half_abs_lt_maxEigenvalueNorm_and_lt_abs hx_gt2).1
      have hx_pos : 0 < |fibTrace M_A M_B (k + 1 + d)| := by linarith
      have hlog_gt : Real.log |fibTrace M_A M_B (k + 1 + d)| - Real.log 2 <
          Real.log (maxEigenvalueNorm (fibTrace M_A M_B (k + 1 + d))) := by
        rw [← Real.log_div (ne_of_gt hx_pos) two_ne_zero]
        exact Real.log_lt_log (half_pos hx_pos) hhalf
      have hfn_pos : 0 < (fibLen (k + 1 + d) : ℝ) := Nat.cast_pos.mpr (fibLen_pos _)
      dsimp [supercellGrowthRate]
      rw [← sub_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hfn_pos)
    · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hx_gt2 : 2 < |fibTrace M_A M_B (k + 1 + d)| := hy_gt2 d
      have hlt := (half_abs_lt_maxEigenvalueNorm_and_lt_abs hx_gt2).2
      have hlam_pos : 0 < maxEigenvalueNorm (fibTrace M_A M_B (k + 1 + d)) :=
        maxEigenvalueNorm_pos_of_two_lt_abs hx_gt2
      have hlog_lt : Real.log (maxEigenvalueNorm (fibTrace M_A M_B (k + 1 + d))) <
          Real.log |fibTrace M_A M_B (k + 1 + d)| :=
        Real.log_lt_log hlam_pos hlt
      have hfn_pos : 0 < (fibLen (k + 1 + d) : ℝ) := Nat.cast_pos.mpr (fibLen_pos _)
      dsimp [supercellGrowthRate]
      rw [← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hfn_pos)
  have hr_tendsto : Tendsto (supercellGrowthRate M_A M_B) atTop (nhds R) := by
    have hsum := hlog_div_fib.add hdiff_zero
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by ring
  exact ⟨R, hR_pos, hr_tendsto, hdiff_zero⟩

/-! ### Non-Degenerate Physical FTQ Instantiation -/

/-- **Concrete physical Fibonacci time quasicrystal instantiation (`main.tex:166, 228`)**:
with wave speed `c = 1`, background permittivity `\varepsilon_0 = 1`, modulated permittivities
`\varepsilon_A = 4/5` (`0.8`) and `\varepsilon_B = 3/5` (`0.6`), wavenumber `k = 1`, wave-equation
frequencies `\Omega_j^2 = c^2 k^2 / \varepsilon_j` (`\Omega_0 = 1`, `\Omega_A = \sqrt{5/4}`,
`\Omega_B = \sqrt{5/3}`), and quarter-wave slab durations `\tau_j = \pi / (2 \Omega_j)`,
the supercell transfer matrices `M_A, M_B \in SU(1,1)` satisfy `InKGap` at `\mathcal{F}_0`,
`\mathcal{F}_1`, and `\mathcal{F}_2`, lie in a super `$k$` gap (`InSuperKGap M_A M_B`), and
have strictly positive asymptotic energy growth rate `R \in (0, \infty)`. -/
theorem physical_ftq_superKGap_and_positive_growth_rate_witness :
    let c : ℝ := 1
    let ε₀ : ℝ := 1
    let ε_A : ℝ := 4 / 5
    let ε_B : ℝ := 3 / 5
    let k : ℝ := 1
    let Ω₀ : ℝ := 1
    let Ω_A : ℝ := Real.sqrt (5 / 4)
    let Ω_B : ℝ := Real.sqrt (5 / 3)
    let τ₀ : ℝ := Real.pi / (2 * Ω₀)
    let τ_A : ℝ := Real.pi / (2 * Ω_A)
    let τ_B : ℝ := Real.pi / (2 * Ω_B)
    let M_A := blockTransferMatrix Ω₀ Ω_A τ₀ τ_A
    let M_B := blockTransferMatrix Ω₀ Ω_B τ₀ τ_B
    Ω₀ ^ 2 = c ^ 2 * k ^ 2 / ε₀ ∧
      Ω_A ^ 2 = c ^ 2 * k ^ 2 / ε_A ∧
      Ω_B ^ 2 = c ^ 2 * k ^ 2 / ε_B ∧
      IsSU11 M_A ∧ IsSU11 M_B ∧
      InKGap (fibTransferMatrix M_A M_B 0) ∧
      InKGap (fibTransferMatrix M_A M_B 1) ∧
      InKGap (fibTransferMatrix M_A M_B 2) ∧
      InSuperKGap M_A M_B ∧
      ∃ R : ℝ, 0 < R ∧ Tendsto (supercellGrowthRate M_A M_B) atTop (nhds R) := by
  intro c ε₀ ε_A ε_B k Ω₀ Ω_A Ω_B τ₀ τ_A τ_B M_A M_B
  have hsqA : Ω_A ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hsqB : Ω_B ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
  have hΩ₀_pos : 0 < Ω₀ := by dsimp [Ω₀]; norm_num
  have hΩ_A_pos : 0 < Ω_A := Real.sqrt_pos.mpr (by norm_num)
  have hΩ_B_pos : 0 < Ω_B := Real.sqrt_pos.mpr (by norm_num)
  have hΩ_A_ne : Ω_A ≠ 0 := ne_of_gt hΩ_A_pos
  have hΩ_B_ne : Ω_B ≠ 0 := ne_of_gt hΩ_B_pos
  have hdisp0 : Ω₀ ^ 2 = c ^ 2 * k ^ 2 / ε₀ := by dsimp [Ω₀, c, k, ε₀]; norm_num
  have hdispA : Ω_A ^ 2 = c ^ 2 * k ^ 2 / ε_A := by
    rw [hsqA]; dsimp [c, k, ε_A]; norm_num
  have hdispB : Ω_B ^ 2 = c ^ 2 * k ^ 2 / ε_B := by
    rw [hsqB]; dsimp [c, k, ε_B]; norm_num
  have hMA_su11 : IsSU11 M_A := isSU11_blockTransferMatrix hΩ₀_pos hΩ_A_pos τ₀ τ_A
  have hMB_su11 : IsSU11 M_B := isSU11_blockTransferMatrix hΩ₀_pos hΩ_B_pos τ₀ τ_B
  have hθ0 : Ω₀ * τ₀ = Real.pi / 2 := by dsimp [Ω₀, τ₀]; ring
  have hθA : Ω_A * τ_A = Real.pi / 2 := by
    dsimp [τ_A]; field_simp [hΩ_A_ne]
  have hθB : Ω_B * τ_B = Real.pi / 2 := by
    dsimp [τ_B]; field_simp [hΩ_B_ne]
  have hx0 : fibTrace M_A M_B 0 = -(Ω_B / Ω₀ + Ω₀ / Ω_B) := by
    rw [fibTrace_zero]
    dsimp [M_B]
    rw [trace_re_blockTransferMatrix, hθ0, hθB, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hx1 : fibTrace M_A M_B 1 = -(Ω_A / Ω₀ + Ω₀ / Ω_A) := by
    rw [fibTrace_one]
    dsimp [M_A]
    rw [trace_re_blockTransferMatrix, hθ0, hθA, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hx2 : fibTrace M_A M_B 2 = Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹ := by
    have heuler_pos : Complex.exp (Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ)) = Complex.I := by
      have harg : Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ) = ((Ω₀ * τ₀ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, hθ0, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have heuler_neg : Complex.exp (-Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ)) = -Complex.I := by
      have harg : -Complex.I * (Ω₀ : ℂ) * (τ₀ : ℂ) = ((-(Ω₀ * τ₀) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, hθ0, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hcosA_c : (Real.cos (Ω_A * τ_A) : ℂ) = 0 := by
      rw [hθA, Real.cos_pi_div_two]; simp
    have hsinA_c : (Real.sin (Ω_A * τ_A) : ℂ) = 1 := by
      rw [hθA, Real.sin_pi_div_two]; simp
    have hcosB_c : (Real.cos (Ω_B * τ_B) : ℂ) = 0 := by
      rw [hθB, Real.cos_pi_div_two]; simp
    have hsinB_c : (Real.sin (Ω_B * τ_B) : ℂ) = 1 := by
      rw [hθB, Real.sin_pi_div_two]; simp
    have hΩ₀_c : (Ω₀ : ℂ) = 1 := rfl
    have hΩ_A_c_ne : (Ω_A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ_A_ne
    have hΩ_B_c_ne : (Ω_B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ_B_ne
    have htr2 : (M_B * M_A).trace = (Ω_A : ℂ) * (Ω_B : ℂ) + ((Ω_A : ℂ) * (Ω_B : ℂ))⁻¹ := by
      dsimp [M_B, M_A]
      simp only [blockTransferMatrix_def, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
        Matrix.mul_apply, slabTransferMatrix_zero_zero, slabTransferMatrix_zero_one,
        slabTransferMatrix_one_zero, slabTransferMatrix_one_one, propTransferMatrix_zero_zero,
        propTransferMatrix_zero_one, propTransferMatrix_one_zero, propTransferMatrix_one_one,
        heuler_pos, heuler_neg, hcosA_c, hsinA_c, hcosB_c, hsinB_c, mul_zero, add_zero, zero_add]
      rw [hΩ₀_c]
      field_simp [hΩ_A_c_ne, hΩ_B_c_ne]
      ring_nf
      have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
        calc
          (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [hI4]
      ring
    rw [fibTrace_two, htr2]
    norm_cast
  have hx0_abs : |fibTrace M_A M_B 0| = Ω_B / Ω₀ + Ω₀ / Ω_B := by
    rw [hx0, abs_neg, abs_of_pos (by positivity)]
  have hx1_abs : |fibTrace M_A M_B 1| = Ω_A / Ω₀ + Ω₀ / Ω_A := by
    rw [hx1, abs_neg, abs_of_pos (by positivity)]
  have hx2_abs : |fibTrace M_A M_B 2| = Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹ := by
    rw [hx2, abs_of_pos (by positivity)]
  have hx0_gt2 : 2 < |fibTrace M_A M_B 0| := by
    rw [hx0_abs]
    have hpos : 0 < Ω_B / Ω₀ + Ω₀ / Ω_B := by positivity
    have hsq : 2 ^ 2 < (Ω_B / Ω₀ + Ω₀ / Ω_B) ^ 2 := by
      have : (Ω_B / Ω₀ + Ω₀ / Ω_B) ^ 2 = Ω_B ^ 2 + 2 + (Ω_B ^ 2)⁻¹ := by
        dsimp [Ω₀]; field_simp [hΩ_B_ne]; ring
      rw [this, hsqB]; norm_num
    nlinarith
  have hx1_gt2 : 2 < |fibTrace M_A M_B 1| := by
    rw [hx1_abs]
    have hpos : 0 < Ω_A / Ω₀ + Ω₀ / Ω_A := by positivity
    have hsq : 2 ^ 2 < (Ω_A / Ω₀ + Ω₀ / Ω_A) ^ 2 := by
      have : (Ω_A / Ω₀ + Ω₀ / Ω_A) ^ 2 = Ω_A ^ 2 + 2 + (Ω_A ^ 2)⁻¹ := by
        dsimp [Ω₀]; field_simp [hΩ_A_ne]; ring
      rw [this, hsqA]; norm_num
    nlinarith
  have hx2_gt2 : 2 < |fibTrace M_A M_B 2| := by
    rw [hx2_abs]
    have hpos : 0 < Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹ := by positivity
    have hsq : 2 ^ 2 < (Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹) ^ 2 := by
      have hne : Ω_A * Ω_B ≠ 0 := mul_ne_zero hΩ_A_ne hΩ_B_ne
      have : (Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹) ^ 2 = Ω_A ^ 2 * Ω_B ^ 2 + 2 + (Ω_A ^ 2 * Ω_B ^ 2)⁻¹ := by
        field_simp [hne]; ring
      rw [this, hsqA, hsqB]; norm_num
    nlinarith
  have hx0_le_hx2 : |fibTrace M_A M_B 0| ≤ |fibTrace M_A M_B 2| := by
    rw [hx0_abs, hx2_abs]
    have hp0 : 0 < Ω_B / Ω₀ + Ω₀ / Ω_B := by positivity
    have hp2 : 0 < Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹ := by positivity
    have hsq : (Ω_B / Ω₀ + Ω₀ / Ω_B) ^ 2 ≤ (Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹) ^ 2 := by
      have hne : Ω_A * Ω_B ≠ 0 := mul_ne_zero hΩ_A_ne hΩ_B_ne
      have h1 : (Ω_B / Ω₀ + Ω₀ / Ω_B) ^ 2 = Ω_B ^ 2 + 2 + (Ω_B ^ 2)⁻¹ := by
        dsimp [Ω₀]; field_simp [hΩ_B_ne]; ring
      have h2 : (Ω_A * Ω_B + (Ω_A * Ω_B)⁻¹) ^ 2 =
          Ω_A ^ 2 * Ω_B ^ 2 + 2 + (Ω_A ^ 2 * Ω_B ^ 2)⁻¹ := by
        field_simp [hne]; ring
      rw [h1, h2, hsqA, hsqB]; norm_num
    nlinarith
  have hgap0 : InKGap (fibTransferMatrix M_A M_B 0) :=
    (inKGap_fibTransferMatrix_iff M_A M_B 0).mpr hx0_gt2
  have hgap1 : InKGap (fibTransferMatrix M_A M_B 1) :=
    (inKGap_fibTransferMatrix_iff M_A M_B 1).mpr hx1_gt2
  have hgap2 : InKGap (fibTransferMatrix M_A M_B 2) :=
    (inKGap_fibTransferMatrix_iff M_A M_B 2).mpr hx2_gt2
  have hsuper : InSuperKGap M_A M_B :=
    inSuperKGap_of_escape_regime hMA_su11 hMB_su11 (k := 0) hgap1 hgap2 hx0_le_hx2
  obtain ⟨R, hR_pos, hr_tendsto, _⟩ :=
    tendsto_supercellGrowthRate_of_escape_regime hMA_su11 hMB_su11 (k := 0) hgap1 hgap2 hx0_le_hx2
  exact ⟨hdisp0, hdispA, hdispB, hMA_su11, hMB_su11, hgap0, hgap1, hgap2, hsuper, R, hR_pos,
    hr_tendsto⟩

end Papers.arxiv_2511_11140
