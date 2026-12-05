module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2512_05190.DeterministicDivision

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division-Size Noise, Cell-Size Regulation, and Green's Function Solution

Formalization of Sections 4.1–4.2 and Appendices B–C of Farshid Jafarpour,
"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"
(`arXiv:2512.05190v2`).

## Main declarations

- `symBirthRate`, `symDivRate`, `treeBirthDensity`, `symBirthRate_solves_renewal`,
  `integral_symBirthRate_Ioi`, `integral_treeBirthDensity_Ioi`: steady-state birth/division rates
  and noise-independent renewal equation.
- `transportDiffOp`, `smoothingOp`, `fokkerPlanckSizeOp`, `transportDiffOp_smoothingOp`,
  `detGeneralSizeDensity`, `expMovingAvg`, `smoothingOp_expMovingAvg`,
  `fokkerPlanckSizeOp_expMovingAvg_detGeneralSizeDensity`, `absorbedMassZero`,
  `absorbedMassZero_add_integral_expMovingAvg`: operator factorization, exponential smoothing
  solution, and total probability normalization.
- `wronskian_homSol`, `greenKernel`, `greenIntegral_eq_expMovingAvg`,
  `asympSizeExpansion`, `fokkerPlanckSizeOp_asympSizeExpansion`: Wronskian of `homSol1`/`homSol2`,
  Green's function equivalence, and small-`\sigma` singular perturbation residual.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{sec:sym_birth_rate}`,
  `\label{eq:sym_birth_rate_renew}` Eq. 32, `\label{eq:gen_EL}` Eq. 34, `\label{eq:birth_rate}`
  Eq. 37), Section 4.2 (`\label{eq:n_SPT}` Eq. 40, `\label{eq:n(s)_exact}` Eq. 43, Eq. 44),
  Appendix B (`\label{sec:greens}`, Eqs. 63–67), and Appendix C (`\label{sec:asymp_exp}`,
  Eqs. 70–74).
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory Real Set Topology

public section

private lemma exp_cancel_sq (σ x : ℝ) : Real.exp (x / σ ^ 2) * Real.exp (-x / σ ^ 2) = 1 := by
  rw [← Real.exp_add, show x / σ ^ 2 + -x / σ ^ 2 = 0 by ring, Real.exp_zero]

private lemma exp_le_one_neg_div {s' σ : ℝ} (hs' : 0 ≤ s') : Real.exp (-s' / σ ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg σ))

/-! ### Section 4.1: Population Birth and Division Rates -/

/-- Steady-state per-capita birth-rate density
`\beta(s) = 2 f_b^{\mathrm{lin}}(s) / (s \langle 1/s_b \rangle_{\mathrm{lin}})`. -/
noncomputable def symBirthRate (fLinBirth : ℝ → ℝ) (invMean s : ℝ) : ℝ :=
  2 * fLinBirth s / (s * invMean)

@[simp]
lemma symBirthRate_apply (fLinBirth : ℝ → ℝ) (invMean s : ℝ) :
    symBirthRate fLinBirth invMean s = 2 * fLinBirth s / (s * invMean) := by
  unfold symBirthRate; rfl

/-- Steady-state per-capita division-rate density `\alpha(s) = \tfrac{1}{4}\beta(s/2)`. -/
noncomputable def symDivRate (fLinBirth : ℝ → ℝ) (invMean s : ℝ) : ℝ :=
  (1 / 4) * symBirthRate fLinBirth invMean (s / 2)

@[simp]
lemma symDivRate_apply (fLinBirth : ℝ → ℝ) (invMean s : ℝ) :
    symDivRate fLinBirth invMean s = (1 / 4) * symBirthRate fLinBirth invMean (s / 2) := by
  unfold symDivRate; rfl

/-- Tree-ensemble birth-size probability density
`f_b^{\mathrm{tree}}(s) = f_b^{\mathrm{lin}}(s) / (s \langle 1/s_b \rangle_{\mathrm{lin}})`. -/
noncomputable def treeBirthDensity (fLinBirth : ℝ → ℝ) (invMean s : ℝ) : ℝ :=
  fLinBirth s / (s * invMean)

@[simp]
lemma treeBirthDensity_apply (fLinBirth : ℝ → ℝ) (invMean s : ℝ) :
    treeBirthDensity fLinBirth invMean s = fLinBirth s / (s * invMean) := by
  unfold treeBirthDensity; rfl

/-- The per-capita birth-rate density is twice the tree-ensemble birth-size density. -/
lemma symBirthRate_eq_two_mul_treeBirthDensity (fLinBirth : ℝ → ℝ) (invMean s : ℝ) :
    symBirthRate fLinBirth invMean s = 2 * treeBirthDensity fLinBirth invMean s := by
  simp only [symBirthRate_apply, treeBirthDensity_apply]; ring

/-- Simplified expression for the symmetric per-capita division-rate density. -/
lemma symDivRate_eq_div (fLinBirth : ℝ → ℝ) (invMean s : ℝ) :
    symDivRate fLinBirth invMean s = fLinBirth (s / 2) / (s * invMean) := by
  simp only [symDivRate_apply, symBirthRate_apply]
  by_cases hs : s = 0
  · simp [hs]
  by_cases hinv : invMean = 0
  · simp [hinv]
  field_simp; norm_num

/-- Whenever `fLinBirth` is stationary under `fLinCond`, `symBirthRate` solves the steady-state
birth-rate renewal equation. -/
theorem symBirthRate_solves_renewal {fLinBirth : ℝ → ℝ} {fLinCond : ℝ → ℝ → ℝ}
    {invMean s_b : ℝ} (hs_b : s_b ≠ 0)
    (hstat : fLinBirth s_b =
      2 * ∫ s_b' in Ioi (0 : ℝ), fLinBirth s_b' * fLinCond (2 * s_b) s_b') :
    symBirthRate fLinBirth invMean s_b =
      ∫ s_b' in Ioi (0 : ℝ),
        (2 * s_b' / s_b) * symBirthRate fLinBirth invMean s_b' * fLinCond (2 * s_b) s_b' := by
  have hcongr :
      ∫ s_b' in Ioi (0 : ℝ),
        (2 * s_b' / s_b) * symBirthRate fLinBirth invMean s_b' * fLinCond (2 * s_b) s_b' =
      ∫ s_b' in Ioi (0 : ℝ),
        (4 / (s_b * invMean)) * (fLinBirth s_b' * fLinCond (2 * s_b) s_b') := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s_b' hs_b' ↦ ?_
    simp only [symBirthRate_apply]
    by_cases hinv : invMean = 0
    · simp [hinv]
    have hs_b'_ne : s_b' ≠ 0 := ne_of_gt hs_b'
    field_simp; ring
  rw [hcongr, integral_const_mul, symBirthRate_apply, hstat]
  by_cases hinv : invMean = 0
  · simp [hinv]
  field_simp; ring

/-- Normalization `\int_0^\infty f_b^{\mathrm{tree}}(s)\,ds = 1` when
`\int_0^\infty f_b^{\mathrm{lin}}(s)/s\,ds = \mathrm{invMean} \ne 0`. -/
theorem integral_treeBirthDensity_Ioi {fLinBirth : ℝ → ℝ} {invMean : ℝ}
    (hinv : invMean ≠ 0) (hmom : ∫ s in Ioi (0 : ℝ), fLinBirth s / s = invMean) :
    ∫ s in Ioi (0 : ℝ), treeBirthDensity fLinBirth invMean s = 1 := by
  have hcongr : ∫ s in Ioi (0 : ℝ), treeBirthDensity fLinBirth invMean s =
      ∫ s in Ioi (0 : ℝ), invMean⁻¹ * (fLinBirth s / s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      simp only [treeBirthDensity_apply]; ring
  rw [hcongr, integral_const_mul, hmom, inv_mul_cancel₀ hinv]

/-- Normalization `\int_0^\infty \beta(s)\,ds = 2` of the steady-state per-capita birth rate. -/
theorem integral_symBirthRate_Ioi {fLinBirth : ℝ → ℝ} {invMean : ℝ}
    (hinv : invMean ≠ 0) (hmom : ∫ s in Ioi (0 : ℝ), fLinBirth s / s = invMean) :
    ∫ s in Ioi (0 : ℝ), symBirthRate fLinBirth invMean s = 2 := by
  have hcongr : ∫ s in Ioi (0 : ℝ), symBirthRate fLinBirth invMean s =
      ∫ s in Ioi (0 : ℝ), 2 * treeBirthDensity fLinBirth invMean s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      symBirthRate_eq_two_mul_treeBirthDensity fLinBirth invMean s
  rw [hcongr, integral_const_mul, integral_treeBirthDensity_Ioi hinv hmom, mul_one]

/-! ### Section 4.2: Operator Factorization and Exponential Moving Average -/

/-- Deterministic growth transport differential operator `(-s \partial_s - 2) n(s)`. -/
noncomputable def transportDiffOp (n : ℝ → ℝ) (s : ℝ) : ℝ := -s * deriv n s - 2 * n s

@[simp]
lemma transportDiffOp_apply (n : ℝ → ℝ) (s : ℝ) :
    transportDiffOp n s = -s * deriv n s - 2 * n s := by unfold transportDiffOp; rfl

/-- Exponential smoothing differential operator `(1 - \sigma^2 \partial_s) n(s)`. -/
noncomputable def smoothingOp (σ : ℝ) (n : ℝ → ℝ) (s : ℝ) : ℝ := n s - σ ^ 2 * deriv n s

@[simp]
lemma smoothingOp_apply (σ : ℝ) (n : ℝ → ℝ) (s : ℝ) :
    smoothingOp σ n s = n s - σ ^ 2 * deriv n s := by unfold smoothingOp; rfl

/-- Steady-state cell-size Fokker-Planck differential operator
`\sigma^2 s n''(s) + (2\sigma^2 - s) n'(s) - 2 n(s)`. -/
noncomputable def fokkerPlanckSizeOp (σ : ℝ) (n : ℝ → ℝ) (s : ℝ) : ℝ :=
  σ ^ 2 * s * deriv (deriv n) s + (2 * σ ^ 2 - s) * deriv n s - 2 * n s

@[simp]
lemma fokkerPlanckSizeOp_apply (σ : ℝ) (n : ℝ → ℝ) (s : ℝ) :
    fokkerPlanckSizeOp σ n s =
      σ ^ 2 * s * deriv (deriv n) s + (2 * σ ^ 2 - s) * deriv n s - 2 * n s := by
  unfold fokkerPlanckSizeOp; rfl

/-- Exact operator factorization `(-s \partial_s - 2)((1 - \sigma^2 \partial_s) n)(s) =
\sigma^2 s n''(s) + (2\sigma^2 - s) n'(s) - 2 n(s)`. -/
theorem transportDiffOp_smoothingOp (σ : ℝ) {n : ℝ → ℝ} {s : ℝ}
    (hn : DifferentiableAt ℝ n s) (hdn : DifferentiableAt ℝ (deriv n) s) :
    transportDiffOp (smoothingOp σ n) s = fokkerPlanckSizeOp σ n s := by
  have hd : HasDerivAt (smoothingOp σ n) (deriv n s - σ ^ 2 * deriv (deriv n) s) s :=
    hn.hasDerivAt.sub (hdn.hasDerivAt.const_mul (σ ^ 2))
  simp only [transportDiffOp_apply, smoothingOp_apply, fokkerPlanckSizeOp_apply, hd.deriv]; ring

/-- Deterministic (`\sigma = 0`) generalized inverse-square cell-size distribution
`n_0(s) = \frac{2}{\langle 1/s_b \rangle_{\mathrm{lin}}} \frac{F_b(s) - F_b(s/2)}{s^2}`. -/
noncomputable def detGeneralSizeDensity (F_b : ℝ → ℝ) (invMean s : ℝ) : ℝ :=
  (2 / invMean) * (F_b s - F_b (s / 2)) / s ^ 2

@[simp]
lemma detGeneralSizeDensity_apply (F_b : ℝ → ℝ) (invMean s : ℝ) :
    detGeneralSizeDensity F_b invMean s = (2 / invMean) * (F_b s - F_b (s / 2)) / s ^ 2 := by
  unfold detGeneralSizeDensity; rfl

/-- One-sided exponential moving average
`\frac{1}{\sigma^2} \int_s^\infty n_0(s') e^{(s - s')/\sigma^2}\,ds'`. -/
noncomputable def expMovingAvg (σ : ℝ) (n₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / σ ^ 2) * ∫ s' in Ioi s, n₀ s' * Real.exp ((s - s') / σ ^ 2)

@[simp]
lemma expMovingAvg_apply (σ : ℝ) (n₀ : ℝ → ℝ) (s : ℝ) :
    expMovingAvg σ n₀ s = (1 / σ ^ 2) * ∫ s' in Ioi s, n₀ s' * Real.exp ((s - s') / σ ^ 2) := by
  unfold expMovingAvg; rfl

lemma expMovingAvg_eq_mul_integral (σ : ℝ) (n₀ : ℝ → ℝ) (y : ℝ) :
    expMovingAvg σ n₀ y =
      (1 / σ ^ 2) * Real.exp (y / σ ^ 2) * ∫ s' in Ioi y, n₀ s' * Real.exp (-s' / σ ^ 2) := by
  have hcongr : ∫ s' in Ioi y, n₀ s' * Real.exp ((y - s') / σ ^ 2) =
      ∫ s' in Ioi y, Real.exp (y / σ ^ 2) * (n₀ s' * Real.exp (-s' / σ ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s' _ ↦ by
      rw [show (y - s') / σ ^ 2 = y / σ ^ 2 + -s' / σ ^ 2 by ring, Real.exp_add]; ring
  rw [expMovingAvg_apply, hcongr, integral_const_mul]; ring

private lemma hasDerivAt_expMovingAvg_of_lt {σ a s : ℝ} (has : a < s)
    {n₀ : ℝ → ℝ} (hcont : ContinuousAt n₀ s)
    (hint : IntegrableOn (fun s' ↦ n₀ s' * Real.exp (-s' / σ ^ 2)) (Ioi a)) :
    HasDerivAt (expMovingAvg σ n₀) ((expMovingAvg σ n₀ s - n₀ s) / σ ^ 2) s := by
  let g : ℝ → ℝ := fun s' ↦ n₀ s' * Real.exp (-s' / σ ^ 2)
  have hsplit : ∀ {y : ℝ}, a < y →
      ∫ s' in Ioi a, g s' = (∫ s' in Ioc a y, g s') + ∫ s' in Ioi y, g s' := fun hy ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi hy.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hy.le))]
  have hev : expMovingAvg σ n₀ =ᶠ[𝓝 s] ((fun y ↦ (1 / σ ^ 2) * Real.exp (y / σ ^ 2)) *
      fun y ↦ (∫ s' in Ioi a, g s') - ∫ s' in a..y, g s') := by
    filter_upwards [Ioi_mem_nhds has] with y (hy : a < y)
    dsimp only [Pi.mul_apply]
    rw [expMovingAvg_eq_mul_integral, intervalIntegral.integral_of_le hy.le]
    have hs' := hsplit hy; congr 1; linarith
  have hg_int : IntervalIntegrable g volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).mpr (hint.mono_set Ioc_subset_Ioi_self)
  have hg_sm : StronglyMeasurableAtFilter g (𝓝 s) volume :=
    ⟨Ioi a, Ioi_mem_nhds has, hint.aestronglyMeasurable⟩
  have hd_int : HasDerivAt (fun y ↦ (∫ s' in Ioi a, g s') - ∫ s' in a..y, g s') (-g s) s :=
    (intervalIntegral.integral_hasDerivAt_right hg_int hg_sm
      (hcont.mul (by fun_prop))).const_sub (∫ s' in Ioi a, g s')
  have hd_pref : HasDerivAt (fun y ↦ (1 / σ ^ 2) * Real.exp (y / σ ^ 2))
      ((1 / σ ^ 2) * (Real.exp (s / σ ^ 2) * (1 / σ ^ 2))) s :=
    (((hasDerivAt_id s).div_const (σ ^ 2)).exp).const_mul (1 / σ ^ 2)
  refine ((hd_pref.mul hd_int).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsplit0 := hsplit has
  rw [expMovingAvg_eq_mul_integral, intervalIntegral.integral_of_le has.le]
  dsimp only [g] at hsplit0 ⊢
  rw [show (∫ s' in Ioi a, n₀ s' * Real.exp (-s' / σ ^ 2)) -
      ∫ s' in Ioc a s, n₀ s' * Real.exp (-s' / σ ^ 2) =
    ∫ s' in Ioi s, n₀ s' * Real.exp (-s' / σ ^ 2) by linarith [hsplit0]]
  have halg : (1 / σ ^ 2) * (Real.exp (s / σ ^ 2) * (1 / σ ^ 2)) *
        (∫ s' in Ioi s, n₀ s' * Real.exp (-s' / σ ^ 2)) +
      (1 / σ ^ 2) * Real.exp (s / σ ^ 2) * -(n₀ s * Real.exp (-s / σ ^ 2)) =
      ((1 / σ ^ 2) * Real.exp (s / σ ^ 2) *
          (∫ s' in Ioi s, n₀ s' * Real.exp (-s' / σ ^ 2)) -
        n₀ s * (Real.exp (s / σ ^ 2) * Real.exp (-s / σ ^ 2))) / σ ^ 2 := by ring
  rw [halg, exp_cancel_sq, mul_one]

/-- Derivative of the one-sided exponential moving average at a continuity point `s` of `n₀`. -/
theorem hasDerivAt_expMovingAvg {σ : ℝ} {n₀ : ℝ → ℝ} {s : ℝ} (hcont : ContinuousAt n₀ s)
    (hint : IntegrableOn (fun s' ↦ n₀ s' * Real.exp (-s' / σ ^ 2)) (Ioi (s - 1))) :
    HasDerivAt (expMovingAvg σ n₀) ((expMovingAvg σ n₀ s - n₀ s) / σ ^ 2) s :=
  hasDerivAt_expMovingAvg_of_lt (by linarith) hcont hint

/-- Right-inverse property `(1 - \sigma^2 \partial_s)(\mathrm{expMovingAvg}_\sigma(n_0))(s) =
n_0(s)` of the one-sided exponential moving average. -/
theorem smoothingOp_expMovingAvg {σ : ℝ} (hσ : σ ≠ 0) {n₀ : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousAt n₀ s)
    (hint : IntegrableOn (fun s' ↦ n₀ s' * Real.exp (-s' / σ ^ 2)) (Ioi (s - 1))) :
    smoothingOp σ (expMovingAvg σ n₀) s = n₀ s := by
  have hd := hasDerivAt_expMovingAvg hcont hint
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp only [smoothingOp_apply, hd.deriv]; field_simp; ring

lemma fokkerPlanckSizeOp_expMovingAvg_eq_transportDiffOp {σ : ℝ} (hσ : σ ≠ 0)
    {n₀ : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hcont : ContinuousOn n₀ (Ioi 0))
    (hint : IntegrableOn (fun s' ↦ n₀ s' * Real.exp (-s' / σ ^ 2)) (Ioi 0))
    (hdiff : DifferentiableAt ℝ n₀ s) :
    fokkerPlanckSizeOp σ (expMovingAvg σ n₀) s = transportDiffOp n₀ s := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hev : smoothingOp σ (expMovingAvg σ n₀) =ᶠ[𝓝 s] n₀ := by
    filter_upwards [Ioi_mem_nhds hs] with x (hx : 0 < x)
    have hd := hasDerivAt_expMovingAvg_of_lt (a := x / 2) (s := x) (half_lt_self hx)
      (hcont.continuousAt (Ioi_mem_nhds hx)) (hint.mono_set (Ioi_subset_Ioi (half_pos hx).le))
    simp only [smoothingOp_apply, hd.deriv]; field_simp; ring
  have hd_ema : DifferentiableAt ℝ (expMovingAvg σ n₀) s :=
    (hasDerivAt_expMovingAvg_of_lt (a := s / 2) (s := s) (half_lt_self hs)
      (hcont.continuousAt (Ioi_mem_nhds hs))
      (hint.mono_set (Ioi_subset_Ioi (half_pos hs).le))).differentiableAt
  have hd_deriv_ema : DifferentiableAt ℝ (deriv (expMovingAvg σ n₀)) s := by
    have h1 : (fun x ↦ (expMovingAvg σ n₀ x - smoothingOp σ (expMovingAvg σ n₀) x) / σ ^ 2) =
        deriv (expMovingAvg σ n₀) := by ext x; simp only [smoothingOp_apply]; field_simp; ring
    rw [← h1]; exact (hd_ema.sub (hdiff.congr_of_eventuallyEq hev)).div_const (σ ^ 2)
  rw [← transportDiffOp_smoothingOp σ hd_ema hd_deriv_ema]
  simp only [transportDiffOp_apply, hev.eq_of_nhds, hev.deriv_eq]

/-- The deterministic generalized inverse-square density `detGeneralSizeDensity F_b invMean`
solves `(-s \partial_s - 2) n_0(s) = \alpha(s) - \beta(s)` when `F_b' = fLinBirth`. -/
theorem transportDiffOp_detGeneralSizeDensity {F_b fLinBirth : ℝ → ℝ} {invMean s : ℝ}
    (hs : s ≠ 0) (hd1 : HasDerivAt F_b (fLinBirth s) s)
    (hd2 : HasDerivAt F_b (fLinBirth (s / 2)) (s / 2)) :
    transportDiffOp (detGeneralSizeDensity F_b invMean) s =
      symDivRate fLinBirth invMean s - symBirthRate fLinBirth invMean s := by
  have hd_half : HasDerivAt (fun x ↦ F_b (x / 2)) (fLinBirth (s / 2) * (1 / 2)) s :=
    hd2.comp s (by simpa using (hasDerivAt_id s).div_const (2 : ℝ))
  have hd_quot : HasDerivAt (detGeneralSizeDensity F_b invMean)
      (((2 / invMean) * (fLinBirth s - fLinBirth (s / 2) * (1 / 2)) * s ^ 2 -
        (2 / invMean) * (F_b s - F_b (s / 2)) * (2 * s)) / (s ^ 2) ^ 2) s :=
    ((hd1.sub hd_half).const_mul (2 / invMean)).div
      (by simpa using hasDerivAt_pow 2 s) (pow_ne_zero 2 hs)
  simp only [transportDiffOp_apply, detGeneralSizeDensity_apply, hd_quot.deriv,
    symDivRate_eq_div, symBirthRate_apply]
  by_cases hinv : invMean = 0
  · simp [hinv]
  field_simp; ring

/-- The one-sided exponential moving average of `detGeneralSizeDensity F_b invMean` solves the
steady-state cell-size Fokker-Planck equation `fokkerPlanckSizeOp σ n s = α(s) - β(s)`. -/
theorem fokkerPlanckSizeOp_expMovingAvg_detGeneralSizeDensity {σ : ℝ} (hσ : σ ≠ 0)
    {F_b fLinBirth : ℝ → ℝ} {invMean s : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn (detGeneralSizeDensity F_b invMean) (Ioi 0))
    (hint : IntegrableOn
      (fun s' ↦ detGeneralSizeDensity F_b invMean s' * Real.exp (-s' / σ ^ 2)) (Ioi 0))
    (hd1 : HasDerivAt F_b (fLinBirth s) s) (hd2 : HasDerivAt F_b (fLinBirth (s / 2)) (s / 2)) :
    fokkerPlanckSizeOp σ (expMovingAvg σ (detGeneralSizeDensity F_b invMean)) s =
      symDivRate fLinBirth invMean s - symBirthRate fLinBirth invMean s := by
  have hd_half : HasDerivAt (fun x ↦ F_b (x / 2)) (fLinBirth (s / 2) * (1 / 2)) s :=
    hd2.comp s (by simpa using (hasDerivAt_id s).div_const (2 : ℝ))
  have hdiff : DifferentiableAt ℝ (detGeneralSizeDensity F_b invMean) s :=
    ((hd1.sub hd_half).const_mul (2 / invMean)).differentiableAt.div
      (differentiableAt_id.pow 2) (pow_ne_zero 2 hs.ne')
  rw [fokkerPlanckSizeOp_expMovingAvg_eq_transportDiffOp hσ hs hcont hint hdiff,
    transportDiffOp_detGeneralSizeDensity hs.ne' hd1 hd2]

/-- Probability mass absorbed at the `s = 0` boundary,
`n_{\mathrm{abs}} = \int_0^\infty n_0(s') e^{-s'/\sigma^2}\,ds'`. -/
noncomputable def absorbedMassZero (σ : ℝ) (n₀ : ℝ → ℝ) : ℝ :=
  ∫ s' in Ioi (0 : ℝ), n₀ s' * Real.exp (-s' / σ ^ 2)

@[simp]
lemma absorbedMassZero_apply (σ : ℝ) (n₀ : ℝ → ℝ) :
    absorbedMassZero σ n₀ = ∫ s' in Ioi (0 : ℝ), n₀ s' * Real.exp (-s' / σ ^ 2) := by
  unfold absorbedMassZero; rfl

private lemma integral_exp_sub_div_Ioc {σ s' : ℝ} (hσ : σ ≠ 0) (hs' : 0 < s') :
    ∫ s in Ioc (0 : ℝ) s', Real.exp ((s - s') / σ ^ 2) =
      σ ^ 2 * (1 - Real.exp (-s' / σ ^ 2)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) s',
      HasDerivAt (fun s ↦ σ ^ 2 * Real.exp ((s - s') / σ ^ 2))
        (Real.exp ((x - s') / σ ^ 2)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun s ↦ (s - s') / σ ^ 2) (1 / σ ^ 2) x := by
      simpa using ((hasDerivAt_id x).sub_const s').div_const (σ ^ 2)
    refine (hlin.exp.const_mul (σ ^ 2)).congr_deriv ?_; field_simp
  rw [← intervalIntegral.integral_of_le hs'.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderiv ((by fun_prop : Continuous fun s ↦ Real.exp ((s - s') / σ ^ 2)).intervalIntegrable 0 s'),
    show (s' - s') / σ ^ 2 = 0 by simp, Real.exp_zero, show (0 - s') / σ ^ 2 = -s' / σ ^ 2 by ring]
  ring

lemma integrableOn_mul_exp_neg_div {σ : ℝ} {n₀ : ℝ → ℝ}
    (hint : IntegrableOn n₀ (Ioi 0)) :
    IntegrableOn (fun s' ↦ n₀ s' * Real.exp (-s' / σ ^ 2)) (Ioi 0) := by
  refine hint.norm.mono' (hint.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s' (hs' : 0 < s')
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_neg_div hs'.le)

lemma fubini_expMovingAvg_pow {σ : ℝ} (hσ : σ ≠ 0) {n₀ : ℝ → ℝ} (k : ℕ)
    (hint0 : IntegrableOn n₀ (Ioi 0)) (hintk : IntegrableOn (fun s' ↦ s' ^ k * n₀ s') (Ioi 0)) :
    ∫ s in Ioi (0 : ℝ), s ^ k * expMovingAvg σ n₀ s =
      (1 / σ ^ 2) *
        ∫ s' in Ioi (0 : ℝ),
          n₀ s' * ∫ s in Ioc (0 : ℝ) s', s ^ k * Real.exp ((s - s') / σ ^ 2) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ :=
    fun p ↦ if p.2 < p.1 then n₀ p.1 * (p.2 ^ k * Real.exp ((p.2 - p.1) / σ ^ 2)) else 0
  have hfst : QuasiMeasurePreserving Prod.fst (μ₀.prod μ₀) μ₀ := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (μ₀.prod μ₀) μ₀ := Measure.quasiMeasurePreserving_snd
  have hG_meas : AEStronglyMeasurable G (μ₀.prod μ₀) := by
    have hn1 := hint0.aestronglyMeasurable.comp_quasiMeasurePreserving hfst
    have hw2 := (continuous_pow k).aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
    have hexp : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.exp ((p.2 - p.1) / σ ^ 2)) (μ₀.prod μ₀) := by fun_prop
    refine ((hn1.mul (hw2.mul hexp)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet).congr
        (Eventually.of_forall fun p ↦ by by_cases hp : p.2 < p.1 <;> simp [G, Set.indicator, hp])
  have hG_int : Integrable G (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s' (hs' : 0 < s')
      have hcongr : EqOn (fun s ↦ G (s', s))
          ((Ioo 0 s').indicator (fun s ↦ n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2))))
          (Ioi 0) :=
        fun s (hs : 0 < s) ↦ by by_cases h1 : s < s' <;> simp [G, hs, h1]
      have hint_s : IntegrableOn (fun s ↦ n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2)))
          (Ioo 0 s') :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs'.le).mp
          ((by fun_prop : Continuous fun s ↦ n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2)))
            |>.intervalIntegrable 0 s')).mono_set Ioo_subset_Ioc_self
      have h_ind : Integrable
          ((Ioo 0 s').indicator (fun s ↦ n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2)))) μ₀ :=
        (integrable_indicator_iff measurableSet_Ioo).mpr
          (hint_s.mono_measure Measure.restrict_le_self)
      exact h_ind.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hcongr hs).symm)
    · refine (hintk.norm.const_mul (σ ^ 2)).mono' hG_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s' (hs' : 0 < s')
      have hcongr : EqOn (fun s ↦ ‖G (s', s)‖)
          ((Ioo 0 s').indicator (fun s ↦ ‖n₀ s'‖ * (‖s ^ k‖ * Real.exp ((s - s') / σ ^ 2))))
          (Ioi 0) := fun s (hs : 0 < s) ↦ by
        by_cases h1 : s < s' <;> simp [G, hs, h1, norm_mul, Real.abs_exp]
      have h_eq : ∫ s in Ioi (0 : ℝ), ‖G (s', s)‖ =
          ‖n₀ s'‖ * ∫ s in Ioc (0 : ℝ) s', ‖s ^ k‖ * Real.exp ((s - s') / σ ^ 2) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
          integral_const_mul, ← integral_Ioc_eq_integral_Ioo]
      have hmono : ∫ s in Ioc (0 : ℝ) s', ‖s ^ k‖ * Real.exp ((s - s') / σ ^ 2) ≤
          s' ^ k * (σ ^ 2 * (1 - Real.exp (-s' / σ ^ 2))) := by
        rw [← integral_exp_sub_div_Ioc hσ hs', ← integral_const_mul]
        refine setIntegral_mono_on
          ((by fun_prop : Continuous fun s ↦ ‖s ^ k‖ * Real.exp ((s - s') / σ ^ 2)).continuousOn
            |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((by fun_prop : Continuous fun s ↦ s' ^ k * Real.exp ((s - s') / σ ^ 2)).continuousOn
            |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc fun s hs ↦ ?_
        rw [Real.norm_of_nonneg (pow_nonneg hs.1.le k)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1.le hs.2 k) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_eq, norm_mul,
        Real.norm_of_nonneg (pow_nonneg hs'.le k)]
      calc ‖n₀ s'‖ * ∫ s in Ioc (0 : ℝ) s', ‖s ^ k‖ * Real.exp ((s - s') / σ ^ 2)
        _ ≤ ‖n₀ s'‖ * (s' ^ k * (σ ^ 2 * (1 - Real.exp (-s' / σ ^ 2)))) :=
            mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
        _ ≤ ‖n₀ s'‖ * (s' ^ k * (σ ^ 2 * 1)) := by
            have h1 : 1 - Real.exp (-s' / σ ^ 2) ≤ 1 := by linarith [Real.exp_pos (-s' / σ ^ 2)]
            gcongr
        _ = σ ^ 2 * (s' ^ k * ‖n₀ s'‖) := by ring
  have hswap := integral_integral_swap (f := fun s s' ↦ G (s', s)) hG_int.swap
  have hLHS : ∫ s in Ioi (0 : ℝ), s ^ k * expMovingAvg σ n₀ s =
      (1 / σ ^ 2) * ∫ s in Ioi (0 : ℝ), ∫ s' in Ioi (0 : ℝ), G (s', s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hcongr : EqOn (fun s' ↦ G (s', s))
        ((Ioi s).indicator (fun s' ↦ n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2)))) (Ioi 0) :=
      fun s' _ ↦ by by_cases h1 : s < s' <;> simp [G, h1]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hs.le),
      expMovingAvg_apply]
    have hmul : ∫ s' in Ioi s, n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2)) =
        s ^ k * ∫ s' in Ioi s, n₀ s' * Real.exp ((s - s') / σ ^ 2) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hmul]; ring
  have hRHS : ∫ s' in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (s', s) =
      ∫ s' in Ioi (0 : ℝ), n₀ s' * ∫ s in Ioc (0 : ℝ) s', s ^ k * Real.exp ((s - s') / σ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s' (hs' : 0 < s') ↦ ?_
    have hcongr : EqOn (fun s ↦ G (s', s))
        ((Ioo 0 s').indicator (fun s ↦ n₀ s' * (s ^ k * Real.exp ((s - s') / σ ^ 2))))
        (Ioi 0) := fun s (hs : 0 < s) ↦ by by_cases h1 : s < s' <;> simp [G, hs, h1]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo]
  rw [hLHS, hswap, hRHS]

/-- Total probability normalization `n_{\mathrm{abs}} + \int_0^\infty n(s)\,ds = 1` for
`n = \mathrm{expMovingAvg}_\sigma(n_0)` whenever `\int_0^\infty n_0(s)\,ds = 1`. -/
theorem absorbedMassZero_add_integral_expMovingAvg {σ : ℝ} (hσ : σ ≠ 0) {n₀ : ℝ → ℝ}
    (hint : IntegrableOn n₀ (Ioi 0)) (hnorm : ∫ s' in Ioi (0 : ℝ), n₀ s' = 1) :
    absorbedMassZero σ n₀ + ∫ s in Ioi (0 : ℝ), expMovingAvg σ n₀ s = 1 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hfub := fubini_expMovingAvg_pow hσ 0 hint (hint.congr (Eventually.of_forall fun _ ↦ by simp))
  simp only [pow_zero, one_mul] at hfub
  have hcongr : (1 / σ ^ 2) *
        ∫ s' in Ioi (0 : ℝ), n₀ s' * ∫ s in Ioc (0 : ℝ) s', Real.exp ((s - s') / σ ^ 2) =
      ∫ s' in Ioi (0 : ℝ), (n₀ s' - n₀ s' * Real.exp (-s' / σ ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s' (hs' : 0 < s') ↦ ?_
    rw [integral_exp_sub_div_Ioc hσ hs']; field_simp
  rw [hfub, hcongr, integral_sub hint (integrableOn_mul_exp_neg_div hint), hnorm,
    absorbedMassZero_apply]; ring

/-! ### Appendix B: Green's Function Method and Wronskian -/

private lemma hasDerivAt_homSol2_ne {σ s : ℝ} (hσ : σ ≠ 0) (hs : 0 < s) :
    HasDerivAt (homSol2 σ)
      (1 - (1 + s / σ ^ 2) * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)) s := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hdiv : HasDerivAt (fun y ↦ y / σ ^ 2) (1 / σ ^ 2) s := by
    simpa using (hasDerivAt_id s).div_const (σ ^ 2)
  have he1 := (Real.hasDerivAt_expIntegralE1 (div_pos hs (sq_pos_of_ne_zero hσ))).comp s hdiv
  have hd : HasDerivAt (homSol2 σ) _ s :=
    ((hasDerivAt_const s (σ ^ 2)).sub ((hasDerivAt_homSol1 σ s).mul he1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [homSol2_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
          homSol1_apply])
  refine hd.congr_deriv ?_
  have hexp : Real.exp (s / σ ^ 2) * Real.exp (-(s / σ ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [homSol1_apply, Function.comp_def]; have hne : s ≠ 0 := hs.ne'
  rw [show 0 - ((1 + s / σ ^ 2) * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2) +
        s * Real.exp (s / σ ^ 2) * (-Real.exp (-(s / σ ^ 2)) / (s / σ ^ 2) * (1 / σ ^ 2))) =
      (Real.exp (s / σ ^ 2) * Real.exp (-(s / σ ^ 2))) * (s / (s / σ ^ 2) * (1 / σ ^ 2)) -
        (1 + s / σ ^ 2) * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2) by ring, hexp]
  congr 1; field_simp

/-- Exact Wronskian identity `W(s) = v_1(s) v_2'(s) - v_1'(s) v_2(s) = -\sigma^2 e^{s/\sigma^2}`
for `s > 0` and `\sigma \ne 0`. -/
theorem wronskian_homSol {σ s : ℝ} (hσ : σ ≠ 0) (hs : 0 < s) :
    homSol1 σ s * deriv (homSol2 σ) s - deriv (homSol1 σ) s * homSol2 σ s =
      -σ ^ 2 * Real.exp (s / σ ^ 2) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [(hasDerivAt_homSol1 σ s).deriv, (hasDerivAt_homSol2_ne hσ hs).deriv]
  simp only [homSol1_apply, homSol2_apply]; field_simp; ring

/-- Green's function `G(s, s') = v_1(\min\{s, s'\}) v_2(\max\{s, s'\}) / W(s')`. -/
noncomputable def greenKernel (σ s s' : ℝ) : ℝ :=
  homSol1 σ (min s s') * homSol2 σ (max s s') / (-σ ^ 2 * Real.exp (s' / σ ^ 2))

@[simp]
lemma greenKernel_apply (σ s s' : ℝ) :
    greenKernel σ s s' =
      homSol1 σ (min s s') * homSol2 σ (max s s') / (-σ ^ 2 * Real.exp (s' / σ ^ 2)) := by
  unfold greenKernel; rfl

private lemma hasDerivAt_homSol2_mul_exp_mul {σ x : ℝ} (hσ : σ ≠ 0) (hx : 0 < x)
    {n₀ : ℝ → ℝ} (hd : DifferentiableAt ℝ n₀ x) :
    HasDerivAt (fun t ↦ homSol2 σ t * Real.exp (-t / σ ^ 2) * t * n₀ t)
      (homSol2 σ x * Real.exp (-x / σ ^ 2) * (-transportDiffOp n₀ x) -
        σ ^ 2 * (n₀ x * Real.exp (-x / σ ^ 2))) x := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hlin : HasDerivAt (fun t ↦ -t / σ ^ 2) (-1 / σ ^ 2) x := by
    simpa using (hasDerivAt_neg x).div_const (σ ^ 2)
  refine (((((hasDerivAt_homSol2_ne hσ hx).mul hlin.exp).mul (hasDerivAt_id x)).mul
    hd.hasDerivAt)).congr_deriv ?_
  have hexp_cancel := exp_cancel_sq σ x
  dsimp only [Pi.mul_apply, id_eq]
  simp only [homSol2_apply, transportDiffOp_apply]
  have h_aux : ((1 - (1 + x / σ ^ 2) * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
        Real.exp (-x / σ ^ 2) +
      (σ ^ 2 - x * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
        (Real.exp (-x / σ ^ 2) * (-1 / σ ^ 2))) = -Real.expIntegralE1 (x / σ ^ 2) := by
    rw [show (1 - (1 + x / σ ^ 2) * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
          Real.exp (-x / σ ^ 2) +
        (σ ^ 2 - x * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
          (Real.exp (-x / σ ^ 2) * (-1 / σ ^ 2)) =
      Real.exp (-x / σ ^ 2) - σ ^ 2 * Real.exp (-x / σ ^ 2) * (1 / σ ^ 2) -
        (Real.exp (x / σ ^ 2) * Real.exp (-x / σ ^ 2)) * Real.expIntegralE1 (x / σ ^ 2) by ring,
      hexp_cancel]; field_simp; rw [sub_self, mul_zero, zero_sub]
  rw [h_aux]
  rw [show (-Real.expIntegralE1 (x / σ ^ 2) * x +
        (σ ^ 2 - x * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
          Real.exp (-x / σ ^ 2) * 1) * n₀ x +
      (σ ^ 2 - x * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
        Real.exp (-x / σ ^ 2) * x * deriv n₀ x =
    (σ ^ 2 - x * Real.exp (x / σ ^ 2) * Real.expIntegralE1 (x / σ ^ 2)) *
      Real.exp (-x / σ ^ 2) * -(-x * deriv n₀ x - 2 * n₀ x) -
    σ ^ 2 * (n₀ x * Real.exp (-x / σ ^ 2)) -
    n₀ x * (x * Real.expIntegralE1 (x / σ ^ 2) *
      (1 - Real.exp (x / σ ^ 2) * Real.exp (-x / σ ^ 2))) by ring, hexp_cancel]; ring

/-- Equivalence between the Green's function integral
`\frac{1}{s}\int_0^\infty G(s, s') \frac{\alpha(s') - \beta(s')}{\sigma^2}\,ds'` and
`\mathrm{expMovingAvg}_\sigma(n_0)(s)` when
`(-s'\partial_{s'} - 2) n_0(s') = \alpha(s') - \beta(s')`. -/
theorem greenIntegral_eq_expMovingAvg {σ : ℝ} (hσ : σ ≠ 0) {n₀ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ n₀ x)
    (hlim0 : Tendsto (fun x ↦ x ^ 2 * n₀ x) (𝓝[>] 0) (𝓝 0))
    (hlimTop : Tendsto (fun x ↦ homSol2 σ x * Real.exp (-x / σ ^ 2) * x * n₀ x) atTop (𝓝 0))
    (hint1 : IntegrableOn (fun x ↦ x * (-transportDiffOp n₀ x)) (Ioc 0 s))
    (hint2 : IntegrableOn
      (fun x ↦ homSol2 σ x * Real.exp (-x / σ ^ 2) * (-transportDiffOp n₀ x)) (Ioi s))
    (hint3 : IntegrableOn (fun x ↦ n₀ x * Real.exp (-x / σ ^ 2)) (Ioi s)) :
    (1 / s) * ∫ s' in Ioi (0 : ℝ), greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2) =
      expMovingAvg σ n₀ s := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h_left_id : EqOn (fun s' ↦ greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2))
      (fun s' ↦ (1 / σ ^ 4) * homSol2 σ s * (s' * (-transportDiffOp n₀ s'))) (Ioc 0 s) := by
    intro s' (hs' : s' ∈ Ioc 0 s)
    simp only [greenKernel_apply, min_eq_right hs'.2, max_eq_left hs'.2, homSol1_apply]
    have hexp_ne : Real.exp (s' / σ ^ 2) ≠ 0 := Real.exp_ne_zero _
    field_simp
  have h_right_id : EqOn (fun s' ↦ greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2))
      (fun s' ↦ (1 / σ ^ 4) * homSol1 σ s *
        (homSol2 σ s' * Real.exp (-s' / σ ^ 2) * (-transportDiffOp n₀ s'))) (Ioi s) := by
    intro s' (hs' : s < s')
    have hexp_eq : (Real.exp (s' / σ ^ 2))⁻¹ = Real.exp (-s' / σ ^ 2) := by
      rw [← Real.exp_neg]; congr 1; ring
    simp only [greenKernel_apply, min_eq_left hs'.le, max_eq_right hs'.le]
    have hexp_ne : Real.exp (s' / σ ^ 2) ≠ 0 := Real.exp_ne_zero _
    rw [show homSol1 σ s * homSol2 σ s' / (-σ ^ 2 * Real.exp (s' / σ ^ 2)) *
        (transportDiffOp n₀ s' / σ ^ 2) = (1 / σ ^ 4) * homSol1 σ s *
          (homSol2 σ s' * (Real.exp (s' / σ ^ 2))⁻¹ * (-transportDiffOp n₀ s')) by field_simp,
      hexp_eq]
  have hint_left : IntegrableOn (fun s' ↦ greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2))
      (Ioc 0 s) := (hint1.const_mul ((1 / σ ^ 4) * homSol2 σ s)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioc h_left_id.symm)
  have hint_right : IntegrableOn (fun s' ↦ greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2))
      (Ioi s) := (hint2.const_mul ((1 / σ ^ 4) * homSol1 σ s)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi h_right_id.symm)
  have hsplit : ∫ s' in Ioi (0 : ℝ), greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2) =
      (∫ s' in Ioc 0 s, greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2)) +
        ∫ s' in Ioi s, greenKernel σ s s' * (transportDiffOp n₀ s' / σ ^ 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi hs.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right]
  have h_ftc_left : ∫ x in Ioc (0 : ℝ) s, x * (-transportDiffOp n₀ x) = s ^ 2 * n₀ s := by
    have hcont_s : Tendsto (fun x ↦ x ^ 2 * n₀ x) (𝓝[<] s) (𝓝 (s ^ 2 * n₀ s)) :=
      (((continuousAt_id.pow 2).mul (hdiff s hs).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
    have hd_on : ∀ x ∈ Ioo (0 : ℝ) s,
        HasDerivAt (fun t ↦ t ^ 2 * n₀ t) (x * (-transportDiffOp n₀ x)) x := fun x hx ↦ by
      refine ((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x).mul
        (hdiff x hx.1).hasDerivAt).congr_deriv ?_
      simp only [transportDiffOp_apply]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs hd_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hint1) hlim0 hcont_s
    rw [intervalIntegral.integral_of_le hs.le] at hftc; linarith
  have h_ftc_right :
      ∫ x in Ioi s, homSol2 σ x * Real.exp (-x / σ ^ 2) * (-transportDiffOp n₀ x) =
        σ ^ 2 * (∫ x in Ioi s, n₀ x * Real.exp (-x / σ ^ 2)) -
          homSol2 σ s * Real.exp (-s / σ ^ 2) * s * n₀ s := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (hasDerivAt_homSol2_mul_exp_mul hσ hs (hdiff s hs)).continuousAt.continuousWithinAt
      (fun x hx ↦ hasDerivAt_homSol2_mul_exp_mul hσ (hs.trans hx) (hdiff x (hs.trans hx)))
      (hint2.sub (hint3.const_mul (σ ^ 2))) hlimTop
    have hsub := integral_sub hint2 (hint3.const_mul (σ ^ 2))
    rw [integral_const_mul] at hsub; linarith
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioc h_left_id,
    setIntegral_congr_fun measurableSet_Ioi h_right_id, integral_const_mul, integral_const_mul,
    h_ftc_left, h_ftc_right, expMovingAvg_eq_mul_integral]
  simp only [homSol1_apply]; have hs_ne : s ≠ 0 := hs.ne'
  rw [show (1 / s) * ((1 / σ ^ 4) * homSol2 σ s * (s ^ 2 * n₀ s) +
        (1 / σ ^ 4) * (s * Real.exp (s / σ ^ 2)) *
          (σ ^ 2 * (∫ x in Ioi s, n₀ x * Real.exp (-x / σ ^ 2)) -
            homSol2 σ s * Real.exp (-s / σ ^ 2) * s * n₀ s)) =
      (1 / σ ^ 2) * Real.exp (s / σ ^ 2) * (∫ x in Ioi s, n₀ x * Real.exp (-x / σ ^ 2)) +
        (s / σ ^ 4) * homSol2 σ s * n₀ s * (1 - Real.exp (s / σ ^ 2) * Real.exp (-s / σ ^ 2))
    by field_simp; ring, exp_cancel_sq, sub_self, mul_zero, add_zero]

/-! ### Appendix C: Small-`σ` Asymptotic Expansion -/

/-- Truncated small-`\sigma` singular perturbation series
`\sum_{k=0}^K \sigma^{2k} n_0^{(k)}(s)` of order `K` in `\sigma^2`. -/
noncomputable def asympSizeExpansion (σ : ℝ) (n₀ : ℝ → ℝ) (K : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), σ ^ (2 * k) * iteratedDeriv k n₀ s

@[simp]
lemma asympSizeExpansion_apply (σ : ℝ) (n₀ : ℝ → ℝ) (K : ℕ) (s : ℝ) :
    asympSizeExpansion σ n₀ K s =
      ∑ k ∈ Finset.range (K + 1), σ ^ (2 * k) * iteratedDeriv k n₀ s := by
  unfold asympSizeExpansion; rfl

/-- Exact steady-state Fokker-Planck PDE residual of the order-`K` singular perturbation series. -/
theorem fokkerPlanckSizeOp_asympSizeExpansion (σ : ℝ) {n₀ : ℝ → ℝ} (K : ℕ) {s : ℝ}
    (hsmooth : ContDiff ℝ (K + 2 : ℕ) n₀) :
    fokkerPlanckSizeOp σ (asympSizeExpansion σ n₀ K) s =
      transportDiffOp n₀ s +
        σ ^ (2 * (K + 1)) * (s * iteratedDeriv (K + 2) n₀ s + 2 * iteratedDeriv (K + 1) n₀ s) := by
  have hdiff_iter : ∀ m : ℕ, m < K + 2 → Differentiable ℝ (iteratedDeriv m n₀) :=
    fun m hm ↦ hsmooth.differentiable_iteratedDeriv m (Nat.cast_lt.mpr hm)
  have hd_term : ∀ k ∈ Finset.range (K + 1), ∀ x,
      HasDerivAt (fun y ↦ σ ^ (2 * k) * iteratedDeriv k n₀ y)
        (σ ^ (2 * k) * iteratedDeriv (k + 1) n₀ x) x := fun k hk x ↦ by
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDeriv_succ]
    exact (hdiff_iter k (by omega) x).hasDerivAt.const_mul (σ ^ (2 * k))
  have hasymp_fn :
      (∑ k ∈ Finset.range (K + 1), fun y ↦ σ ^ (2 * k) * iteratedDeriv k n₀ y) =
        asympSizeExpansion σ n₀ K := by ext y; simp [asympSizeExpansion]
  have hd_asymp : ∀ x, HasDerivAt (asympSizeExpansion σ n₀ K)
      (∑ k ∈ Finset.range (K + 1), σ ^ (2 * k) * iteratedDeriv (k + 1) n₀ x) x := fun x ↦ by
    rw [← hasymp_fn]; exact HasDerivAt.sum fun k hk ↦ hd_term k hk x
  have h_tele : smoothingOp σ (asympSizeExpansion σ n₀ K) =
      fun x ↦ n₀ x - σ ^ (2 * (K + 1)) * iteratedDeriv (K + 1) n₀ x := by
    ext x
    simp only [smoothingOp_apply, asympSizeExpansion_apply, (hd_asymp x).deriv, Finset.mul_sum]
    have hshift :
        ∑ k ∈ Finset.range (K + 1), σ ^ 2 * (σ ^ (2 * k) * iteratedDeriv (k + 1) n₀ x) =
          ∑ k ∈ Finset.range (K + 1), σ ^ (2 * (k + 1)) * iteratedDeriv (k + 1) n₀ x :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show σ ^ (2 * (k + 1)) = σ ^ 2 * σ ^ (2 * k) by rw [Nat.mul_add, pow_add]; ring]; ring
    rw [hshift]
    have htele := Finset.sum_range_sub' (fun k ↦ σ ^ (2 * k) * iteratedDeriv k n₀ x) (K + 1)
    simp only [mul_zero, pow_zero, one_mul, iteratedDeriv_zero] at htele; simpa using htele
  have hd_rhs : HasDerivAt (fun x ↦ n₀ x - σ ^ (2 * (K + 1)) * iteratedDeriv (K + 1) n₀ x)
      (deriv n₀ s - σ ^ (2 * (K + 1)) * iteratedDeriv (K + 2) n₀ s) s := by
    have hK : K + 2 = K + 1 + 1 := by omega
    rw [hK, iteratedDeriv_succ (n := K + 1)]
    exact ((hdiff_iter 0 (by omega)) s).hasDerivAt.sub
      (((hdiff_iter (K + 1) (by omega)) s).hasDerivAt.const_mul (σ ^ (2 * (K + 1))))
  have hd_deriv_ema : Differentiable ℝ (deriv (asympSizeExpansion σ n₀ K)) := by
    have hfun : (∑ k ∈ Finset.range (K + 1), fun x ↦ σ ^ (2 * k) * iteratedDeriv (k + 1) n₀ x) =
        fun x ↦ ∑ k ∈ Finset.range (K + 1), σ ^ (2 * k) * iteratedDeriv (k + 1) n₀ x := by
      ext x; simp
    have hderiv_eq : deriv (asympSizeExpansion σ n₀ K) =
        fun x ↦ ∑ k ∈ Finset.range (K + 1), σ ^ (2 * k) * iteratedDeriv (k + 1) n₀ x := by
      ext x; exact (hd_asymp x).deriv
    rw [hderiv_eq, ← hfun]
    refine Differentiable.sum fun k hk ↦ ?_
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hdiff_iter (k + 1) (by omega)).const_mul (σ ^ (2 * k))
  rw [← transportDiffOp_smoothingOp σ (hd_asymp s).differentiableAt (hd_deriv_ema s), h_tele]
  simp only [transportDiffOp_apply, hd_rhs.deriv]; ring

end

end Papers.arxiv_2512_05190
