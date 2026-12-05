module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.Defs
public import Papers.arxiv_2501_02396.EntropyBasics
public import Papers.arxiv_2501_02396.HobsonConstruction
public import Papers.arxiv_2501_02396.ExpOUModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.BrownianMotion.Planar.Correlated
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2501.02396v1`

This module formalizes standard-Lean-axiom counterexamples witnessing the three algebraic/sign
discrepancies present in `Sonin_03.01.2025.tex`
(`arXiv:2501.02396v1`), paired with the corrected theorems in the main modules:

1. **Line 295 (Section 4)**: omission of $+2e^{-1}$ in
   $\mathbf{E}[Z \ln^+ \tilde{Z}] \le \mathbf{E}[\varphi(Z)] + \mathbf{E}[\varphi(\tilde{Z})]$.
   `log_pos_bound_without_constant_counterexample` refutes the omitted-constant inequality on a
   two-point probability space (`Bool` with weights $1/4$ and $3/4$), matching the sharp bound
   with $+ 2 e^{-1}$ proved in `integral_mul_log_pos_le`.
2. **Line 427 (Section 6, Proposition 6.1)**: swapped correlation factors $\rho$ and
   $\bar{\rho} = \sqrt{1 - \rho^2}$ in the statement
   $\xi_t = \rho\beta(t, Y_t)f'(t, Y_t)$, $H_t = \bar{\rho}\beta(t, Y_t)f'(t, Y_t)$ versus the proof
   (line 435: $H_t := \rho\theta_t$, $\xi_t := \bar{\rho}\theta_t$).
   `hobsonPDE_swapped_rho_counterexample` constructs an explicit `IsHobsonPDESolution` with
   $\rho = 0$, $T = 1$, $\alpha = 0$, $\beta = 1$ on canonical 2D Wiener space whose swapped
   assignment violates `SatisfiesHobsonEquation` (while `hobsonPDE_yields_hobsonEquation` holds).
3. **Line 478 (Section 7)**: wrong time orientation in
   $f_{\mathrm{err}}(t) = \frac{(\mu + \kappa(T - t))^3 - \mu^3}{6\sigma^2\kappa}$.
   `expOUValueFn_printed_formula_counterexample` proves that $f_{\mathrm{err}}$ fails the reduced
   terminal-value ODE $\dot{f}(t) + \frac{1}{2}\lambda(t)^2 = 0$ whenever $\kappa \ne 0$,
   $2 t \ne T$, and $2\mu + \kappa T \ne 0$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Section 4 (`Sonin_03.01.2025.tex:295`): Omitted `+ 2 e⁻¹` Term in Log-Plus Bound -/

/-- Counterexample to the omitted-constant log-plus inequality
$\mathbb{E}[Z \ln^+ \tilde{Z}] \le \mathbb{E}[\varphi(Z)] + \mathbb{E}[\varphi(\tilde{Z})]$ at
`Sonin_03.01.2025.tex:295`: on `Bool` with $P(\{\mathrm{true}\}) = 1/4$,
$P(\{\mathrm{false}\}) = 3/4$ and $Z = \tilde{Z}$ taking values $2$ on `true` and $2/3$ on
`false`, both $Z, \tilde{Z} \in \mathcal{Z}_\varphi$ satisfy all hypotheses while
$\mathbb{E}[Z \ln^+ Z] > 2\mathbb{E}[\varphi(Z)]$ (since $8 < 9$ implies
$\frac{3}{2}\ln 2 < \ln 3$). -/
theorem log_pos_bound_without_constant_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Zset : Set (Ω → ℝ)) (Z Z_tilde : Ω → ℝ),
      IsProbDensitySet P Zset ∧
      Z ∈ finiteEntropyDensitySet P Zset ∧
      Z_tilde ∈ finiteEntropyDensitySet P Zset ∧
      ∫ ω, entropyPhi (Z ω) ∂P + ∫ ω, entropyPhi (Z_tilde ω) ∂P <
        ∫ ω, Z ω * Real.log (max 1 (Z_tilde ω)) ∂P := by
  let w : Bool → ℝ≥0∞ := fun b ↦ if b then (1 / 4 : ℝ≥0∞) else (3 / 4 : ℝ≥0∞)
  let P : Measure Bool := Measure.sum fun b ↦ w b • Measure.dirac b
  have hw_t : (w true).toReal = 1 / 4 := by
    simp only [w, ↓reduceIte, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hw_f : (w false).toReal = 3 / 4 := by
    simp only [w, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hP_univ : P Set.univ = 1 := by
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, tsum_fintype, Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.add_div, show (1 + 3 : ℝ≥0∞) = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Z : Bool → ℝ := fun b ↦ if b then 2 else 2 / 3
  let Zset : Set (Bool → ℝ) := {Z}
  have hZ_nn : ∀ᵐ b ∂P, 0 ≤ Z b := .of_forall fun b ↦ by cases b <;> norm_num [Z]
  have hsum_eval (g : Bool → ℝ) (hg : Integrable g P) :
      ∫ b, g b ∂P = (w true).toReal * g true + (w false).toReal * g false := by
    simp only [P, integral_sum_measure hg, tsum_fintype, Fintype.sum_bool,
      integral_smul_measure, integral_dirac, smul_eq_mul]
  have hZ_sum : ∫ b, Z b ∂P = 1 := by
    rw [hsum_eval Z Integrable.of_finite, hw_t, hw_f]
    norm_num [Z]
  have hZset : IsProbDensitySet P Zset := by
    refine ⟨⟨Z, rfl⟩, convex_singleton Z, ?_⟩
    rintro f rfl
    exact ⟨Measurable.aestronglyMeasurable (by fun_prop), hZ_nn, hZ_sum⟩
  have hPhi_int : Integrable (fun b ↦ entropyPhi (Z b)) P := Integrable.of_finite
  have hZ_mem : Z ∈ finiteEntropyDensitySet P Zset := ⟨rfl, hPhi_int⟩
  have hPhi_val : ∫ b, entropyPhi (Z b) ∂P =
      (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3) := by
    rw [hsum_eval _ hPhi_int, hw_t, hw_f]
    simp only [entropyPhi_apply, Z, ↓reduceIte, Bool.false_eq_true]
    ring
  have hlog_pos_val : ∫ b, Z b * Real.log (max 1 (Z b)) ∂P = (1 / 2 : ℝ) * Real.log 2 := by
    rw [hsum_eval _ Integrable.of_finite, hw_t, hw_f]
    simp only [Z, ↓reduceIte, Bool.false_eq_true]
    have hm1 : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
    have hm2 : max (1 : ℝ) (2 / 3 : ℝ) = 1 := max_eq_left (by norm_num)
    rw [hm1, hm2, Real.log_one]
    ring
  have hlt : 2 * ((1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3)) <
      (1 / 2 : ℝ) * Real.log 2 := by
    have hdiv : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : (3 : ℝ) * Real.log 2 = Real.log (2 ^ 3) := by rw [Real.log_pow]; norm_num
    have h3 : (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) := by rw [Real.log_pow]; norm_num
    have hlog_lt : 3 * Real.log 2 < 2 * Real.log 3 := by
      rw [h2, h3]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [hdiv]
    linarith
  refine ⟨Bool, inferInstance, P, hP_prob, Zset, Z, Z, hZset, hZ_mem, hZ_mem, ?_⟩
  rw [hPhi_val, hlog_pos_val]
  linarith

/-! ### 2. Section 6 (`Sonin_03.01.2025.tex:427`): Swapped `ρ` and `√(1 - ρ²)` in Proposition 6.1 -/

private noncomputable def ceTimeWeight (t : ℝ) : ℝ :=
  (t - 1) ^ 2 / (1 + (t - 1) ^ 2)

private noncomputable def ceFactor (t y : ℝ) : ℝ :=
  1 + (1 / 10 : ℝ) * ceTimeWeight t * Real.arctan y

private noncomputable def ceValue (t y : ℝ) : ℝ :=
  -(2 * (t - 1) + Real.log (ceFactor t y))

private noncomputable def ceTimeWeightDeriv (t : ℝ) : ℝ :=
  2 * (t - 1) / (1 + (t - 1) ^ 2) ^ 2

private noncomputable def ceLambdaSq (t y : ℝ) : ℝ :=
  4 + (2 * ceTimeWeightDeriv t * Real.arctan y - ceTimeWeight t * (2 * y / (1 + y ^ 2) ^ 2)) /
    (10 * ceFactor t y)

private lemma ceTimeWeight_nonneg (t : ℝ) : 0 ≤ ceTimeWeight t := by
  dsimp [ceTimeWeight]; positivity

private lemma ceTimeWeight_lt_one (t : ℝ) : ceTimeWeight t < 1 := by
  dsimp [ceTimeWeight]
  rw [div_lt_one (by positivity)]
  linarith

private lemma ceTimeWeight_pos_of_ne_one {t : ℝ} (ht : t ≠ 1) : 0 < ceTimeWeight t := by
  dsimp [ceTimeWeight]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)) (by positivity)

private lemma ceFactor_bounds (t y : ℝ) :
    (4 / 5 : ℝ) ≤ ceFactor t y ∧ ceFactor t y ≤ (6 / 5 : ℝ) := by
  have harc_bd : |Real.arctan y| ≤ 2 := by
    rw [abs_le]
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan y],
      by linarith [Real.arctan_lt_pi_div_two y]⟩
  have hg0 := ceTimeWeight_nonneg t
  have hg1 := ceTimeWeight_lt_one t
  have hprod : |(1 / 10 : ℝ) * ceTimeWeight t * Real.arctan y| ≤ 1 / 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hg0]
    nlinarith [harc_bd]
  rw [abs_le] at hprod
  dsimp [ceFactor]
  exact ⟨by linarith, by linarith⟩

private lemma ceFactor_pos (t y : ℝ) : 0 < ceFactor t y := by
  linarith [(ceFactor_bounds t y).1]

private lemma contDiff_ceTimeWeight : ContDiff ℝ 2 ceTimeWeight := by
  unfold ceTimeWeight
  refine ((contDiff_id.sub contDiff_const).pow 2).div
    (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)) fun x ↦ ?_
  positivity

private lemma contDiff_arctan_ce : ContDiff ℝ 2 Real.arctan :=
  Real.contDiff_arctan (n := 2)

private lemma contDiff_ceFactor : ContDiff ℝ 2 (Function.uncurry ceFactor) := by
  have heq : Function.uncurry ceFactor =
      fun p : ℝ × ℝ ↦ 1 + (1 / 10 : ℝ) * ceTimeWeight p.1 * Real.arctan p.2 := rfl
  rw [heq]
  exact contDiff_const.add
    ((contDiff_const.mul (contDiff_ceTimeWeight.comp contDiff_fst)).mul
      (contDiff_arctan_ce.comp contDiff_snd))

private lemma contDiff_ceValue : ContDiff ℝ 2 (Function.uncurry ceValue) := by
  have heq : Function.uncurry ceValue =
      fun p : ℝ × ℝ ↦ -(2 * (p.1 - 1) + Real.log (Function.uncurry ceFactor p)) := rfl
  rw [heq]
  refine ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).add ?_).neg
  exact contDiff_ceFactor.log fun p ↦ (ceFactor_pos p.1 p.2).ne'

private lemma hasDerivAt_ceTimeWeight (t : ℝ) :
    HasDerivAt ceTimeWeight (ceTimeWeightDeriv t) t := by
  unfold ceTimeWeight ceTimeWeightDeriv
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hnum : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
    simpa [one_mul, mul_one] using hsub.fun_pow 2
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + (s - 1) ^ 2) (2 * (t - 1)) t :=
    hnum.const_add 1
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  field_simp
  ring

private lemma abs_ceTimeWeightDeriv_le (t : ℝ) : |ceTimeWeightDeriv t| ≤ 1 := by
  unfold ceTimeWeightDeriv
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + (t - 1) ^ 2) ^ 2), div_le_one (by positivity)]
  have h1 : 2 * |t - 1| ≤ 1 + (t - 1) ^ 2 := by
    nlinarith [sq_nonneg (|t - 1| - 1), sq_abs (t - 1)]
  have h2 : 1 + (t - 1) ^ 2 ≤ (1 + (t - 1) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (t - 1)]
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  linarith

private lemma abs_two_mul_div_sq_le (y : ℝ) : |2 * y / (1 + y ^ 2) ^ 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + y ^ 2) ^ 2), div_le_one (by positivity)]
  have h1 : 2 * |y| ≤ 1 + y ^ 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have h2 : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  linarith

private lemma ceLambdaSq_bounds (t y : ℝ) :
    (3 : ℝ) ≤ ceLambdaSq t y ∧ ceLambdaSq t y ≤ 5 := by
  dsimp [ceLambdaSq]
  have h1 := abs_ceTimeWeightDeriv_le t
  have h2 := abs_two_mul_div_sq_le y
  have harc : |Real.arctan y| ≤ 2 := by
    rw [abs_le]
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan y],
      by linarith [Real.arctan_lt_pi_div_two y]⟩
  have hg0 := ceTimeWeight_nonneg t
  have hg1 := ceTimeWeight_lt_one t
  have hnum : |2 * ceTimeWeightDeriv t * Real.arctan y -
      ceTimeWeight t * (2 * y / (1 + y ^ 2) ^ 2)| ≤ 5 := by
    calc |2 * ceTimeWeightDeriv t * Real.arctan y -
          ceTimeWeight t * (2 * y / (1 + y ^ 2) ^ 2)|
        ≤ |2 * ceTimeWeightDeriv t * Real.arctan y| +
          |ceTimeWeight t * (2 * y / (1 + y ^ 2) ^ 2)| := abs_sub _ _
      _ ≤ 2 * 1 * 2 + 1 * 1 := by
          gcongr
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
            gcongr
          · rw [abs_mul, abs_of_nonneg hg0]
            exact mul_le_mul hg1.le h2 (abs_nonneg _) zero_le_one
      _ = 5 := by norm_num
  have hden : 8 ≤ 10 * ceFactor t y := by linarith [(ceFactor_bounds t y).1]
  have hden_pos : 0 < 10 * ceFactor t y := by linarith
  have hdiv : |(2 * ceTimeWeightDeriv t * Real.arctan y -
      ceTimeWeight t * (2 * y / (1 + y ^ 2) ^ 2)) / (10 * ceFactor t y)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact hnum.trans (by linarith)
  rw [abs_le] at hdiv
  exact ⟨by linarith, by linarith⟩

private lemma ceValue_hasDerivAt_t (t y : ℝ) :
    HasDerivAt (fun s ↦ ceValue s y)
      (-(2 + (1 / 10 : ℝ) * ceTimeWeightDeriv t * Real.arctan y / ceFactor t y)) t := by
  have hf : HasDerivAt (fun s ↦ ceFactor s y)
      ((1 / 10 : ℝ) * ceTimeWeightDeriv t * Real.arctan y) t := by
    have h1 := ((hasDerivAt_ceTimeWeight t).const_mul (1 / 10 : ℝ)).mul_const (Real.arctan y)
    exact (h1.const_add 1).congr_deriv (by ring)
  have hlog := hf.log (ceFactor_pos t y).ne'
  have hlin : HasDerivAt (fun s ↦ 2 * (s - 1)) 2 t := by
    simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
  exact (hlin.add hlog).neg

private lemma ceValue_hasDerivAt_y (t y : ℝ) :
    HasDerivAt (ceValue t) (-(ceTimeWeight t / (10 * ceFactor t y * (1 + y ^ 2)))) y := by
  have hf : HasDerivAt (ceFactor t) ((1 / 10 : ℝ) * ceTimeWeight t * (1 + y ^ 2)⁻¹) y := by
    have harc := Real.hasDerivAt_arctan y
    exact (((harc.const_mul ((1 / 10 : ℝ) * ceTimeWeight t))).const_add 1).congr_deriv
      (by ring)
  have hlog := hf.log (ceFactor_pos t y).ne'
  refine ((hlog.const_add (2 * (t - 1))).neg).congr_deriv ?_
  have hc := (ceFactor_pos t y).ne'
  field_simp

private lemma ceValue_deriv_y_eq (t : ℝ) :
    deriv (ceValue t) = fun y ↦ -(ceTimeWeight t / (10 * ceFactor t y * (1 + y ^ 2))) := by
  ext y; exact (ceValue_hasDerivAt_y t y).deriv

private lemma ceValue_hasDerivAt_yy (t y : ℝ) :
    HasDerivAt (deriv (ceValue t))
      (ceTimeWeight t * (ceTimeWeight t + 20 * y * ceFactor t y) /
        (10 * ceFactor t y * (1 + y ^ 2)) ^ 2) y := by
  rw [ceValue_deriv_y_eq t]
  have hden : HasDerivAt (fun z ↦ 10 * ceFactor t z * (1 + z ^ 2))
      (ceTimeWeight t + 20 * y * ceFactor t y) y := by
    have hf : HasDerivAt (ceFactor t) ((1 / 10 : ℝ) * ceTimeWeight t * (1 + y ^ 2)⁻¹) y :=
      (((Real.hasDerivAt_arctan y).const_mul ((1 / 10 : ℝ) * ceTimeWeight t)).const_add 1
        ).congr_deriv (by ring)
    have hq : HasDerivAt (fun z ↦ 1 + z ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).fun_pow 2).const_add 1
    have hprod := (hf.const_mul 10).mul hq
    refine hprod.congr_deriv ?_
    have hpos : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hrec := (hasDerivAt_const y (ceTimeWeight t)).div hden (by
    have := ceFactor_pos t y; positivity)
  refine hrec.neg.congr_deriv ?_
  have hc := (ceFactor_pos t y).ne'
  have hp : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma continuous_ceLambdaSq : Continuous (Function.uncurry ceLambdaSq) := by
  have heq : Function.uncurry ceLambdaSq = fun p : ℝ × ℝ ↦
      4 + (2 * ceTimeWeightDeriv p.1 * Real.arctan p.2 -
        ceTimeWeight p.1 * (2 * p.2 / (1 + p.2 ^ 2) ^ 2)) /
        (10 * ceFactor p.1 p.2) := rfl
  rw [heq]
  have htw : Continuous ceTimeWeight := contDiff_ceTimeWeight.continuous
  have htwd : Continuous ceTimeWeightDeriv := by
    unfold ceTimeWeightDeriv
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).pow 2)
      fun _ ↦ by positivity
  have hf : Continuous (Function.uncurry ceFactor) := contDiff_ceFactor.continuous
  have hq : Continuous (fun y : ℝ ↦ 2 * y / (1 + y ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun _ ↦ by positivity
  refine continuous_const.add (Continuous.div ?_ (continuous_const.mul hf) fun p ↦ ?_)
  · exact ((continuous_const.mul (htwd.comp continuous_fst)).mul
      (Real.continuous_arctan.comp continuous_snd)).sub
      ((htw.comp continuous_fst).mul (hq.comp continuous_snd))
  · exact (mul_pos (by norm_num) (ceFactor_pos p.1 p.2)).ne'

private lemma isHobsonPDESolution_ceValue :
    IsHobsonPDESolution (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun t y ↦ Real.sqrt (ceLambdaSq t y))
      0 1 ceValue := by
  refine ⟨contDiff_ceValue, fun y ↦ ?_, fun t y ↦ ?_⟩
  · simp [ceValue, ceFactor, ceTimeWeight]
  · have hdt := (ceValue_hasDerivAt_t t y).deriv
    have hdy := (ceValue_hasDerivAt_y t y).deriv
    have hdyy := (ceValue_hasDerivAt_yy t y).deriv
    have hsq : Real.sqrt (ceLambdaSq t y) ^ 2 = ceLambdaSq t y :=
      Real.sq_sqrt (by linarith [(ceLambdaSq_bounds t y).1])
    rw [hdt, hdy, hdyy, hsq]
    dsimp only [ceLambdaSq]
    set g := ceTimeWeight t
    set gp := ceTimeWeightDeriv t
    set h := ceFactor t y
    set a := Real.arctan y
    have hc : h ≠ 0 := (ceFactor_pos t y).ne'
    have h1y : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    have hpow : (10 * h * (1 + y ^ 2)) ^ 2 = 100 * h ^ 2 * (1 + y ^ 2) ^ 2 := by ring
    have hcalc : -(2 + (1 / 10 : ℝ) * gp * a / h) +
        (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * (g * (g + 20 * y * h) / (10 * h * (1 + y ^ 2)) ^ 2) -
        (1 / 2 : ℝ) * (1 - (0 : ℝ) ^ 2) * (1 : ℝ) ^ 2 *
          (-(g / (10 * h * (1 + y ^ 2)))) ^ 2 +
        ((0 : ℝ) - 0 * 1 * Real.sqrt (4 + (2 * gp * a - g * (2 * y / (1 + y ^ 2) ^ 2)) /
          (10 * h))) * (-(g / (10 * h * (1 + y ^ 2)))) +
        (1 / 2 : ℝ) * (4 + (2 * gp * a - g * (2 * y / (1 + y ^ 2) ^ 2)) / (10 * h)) = 0 := by
      have hden : 10 * h * (1 + y ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    exact hcalc

private lemma hobsonPDE_swapped_rho_contradiction {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBB : IsFilteredIndepPreBrownian ℱ (![B, B_tilde] : Fin 2 → ℝ≥0 → Ω → ℝ) P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hcBt : ∀ᵐ ω ∂P, Continuous (fun t ↦ B_tilde t ω))
    (hW_ito : IsItoProcess ℱ (correlatedBMCoord 0 ![B, B_tilde]) P B_tilde
      (fun _ _ ↦ 0) (fun _ _ ↦ 1))
    (hlam_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))))
    (hlam_bi : BrownianIntegrable ℱ P
      (fun t ω ↦ Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))))
    (hlam_bdd : ∀ t : ℝ≥0, ∀ ω : Ω, ‖Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))‖ ≤ 3)
    (hθ_pred : IsStronglyPredictable ℱ (fun t ω ↦ deriv (ceValue (t : ℝ)) (B_tilde t ω)))
    (hθ_bi : BrownianIntegrable ℱ P (fun t ω ↦ deriv (ceValue (t : ℝ)) (B_tilde t ω)))
    (hθ_bdd : ∀ t : ℝ≥0, ∀ ω : Ω, ‖deriv (ceValue (t : ℝ)) (B_tilde t ω)‖ ≤ 1)
    (hswap : SatisfiesHobsonEquation (hBB.coord_isFilteredPreBrownianReal 0)
      (hBB.coord_isFilteredPreBrownianReal 1)
      (fun t ω ↦ Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω)))
      (fun t ω ↦ (0 : ℝ) * ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω)))
      (fun t ω ↦ Real.sqrt (1 - (0 : ℝ) ^ 2) *
        ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω)))
      1 (ceValue 0 0)) : False := by
  have : IsProbabilityMeasure P := hBB.isProbabilityMeasure
  let hB := hBB.coord_isFilteredPreBrownianReal 0
  let hBt := hBB.coord_isFilteredPreBrownianReal 1
  let lam : ℝ → ℝ → ℝ := fun t y ↦ Real.sqrt (ceLambdaSq t y)
  let θ : ℝ≥0 → Ω → ℝ := fun t ω ↦ deriv (ceValue (t : ℝ)) (B_tilde t ω)
  have hBt0_ae : ∀ᵐ ω ∂P, B_tilde 0 ω = 0 := hBt.eval_zero_ae_eq_zero
  have hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P :=
    hBB.isFilteredCorrelatedBrownian_zero fun i ↦ by fin_cases i <;> [exact hcB; exact hcBt]
  have htrue := hobsonPDE_yields_hobsonEquation hBBt
    (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (α := fun _ _ ↦ 0) (β := fun _ _ ↦ 1)
    (lam := lam) (T := (1 : ℝ≥0)) (y₀ := (0 : ℝ)) (Y := B_tilde) (f := ceValue)
    hW_ito hBt0_ae isHobsonPDESolution_ceValue hlam_bi.locallyBrownianIntegrable
  rw [SatisfiesHobsonEquation_def] at htrue hswap
  have h1_fun :
      (fun (t : ℝ≥0) ω' ↦
        (1 - (0 : ℝ) ^ 2).sqrt * ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω'))) = θ := by
    ext t ω'; simp [θ]
  have h2_fun :
      (fun (t : ℝ≥0) ω' ↦ (0 : ℝ) * ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω'))) = 0 := by
    ext t ω'; simp
  have htrue' : ∀ᵐ ω ∂P,
      (1 / 2) * itoQuadVar (fun t ω ↦ lam (t : ℝ) (B_tilde t ω)) 1 ω -
        hB.localItoIntegral (0 : ℝ≥0 → Ω → ℝ) 1 ω -
        hBt.localItoIntegral θ 1 ω - (1 / 2) * itoQuadVar θ 1 ω = ceValue 0 0 := by
    filter_upwards [htrue] with ω hω
    simp only [h1_fun, h2_fun] at hω
    have h0q :
        ∫ s in Ioc (0 : ℝ≥0) 1,
            (0 : ℝ) * ((1 : ℝ) * deriv (ceValue (s : ℝ)) (B_tilde s ω)) *
              lam (s : ℝ) (B_tilde s ω) ∂nnvolume = 0 := by
      simp
    rwa [h0q, add_zero] at hω
  have hswap' : ∀ᵐ ω ∂P,
      (1 / 2) * itoQuadVar (fun t ω ↦ lam (t : ℝ) (B_tilde t ω)) 1 ω -
        (hB.localItoIntegral θ 1 ω +
          ∫ s in Ioc 0 1, θ s ω * lam (s : ℝ) (B_tilde s ω) ∂nnvolume) -
        hBt.localItoIntegral (0 : ℝ≥0 → Ω → ℝ) 1 ω -
        (1 / 2) * itoQuadVar (0 : ℝ≥0 → Ω → ℝ) 1 ω = ceValue 0 0 := by
    filter_upwards [hswap] with ω hω
    have h1_eq :
        (fun (t : ℝ≥0) ω' ↦ Real.sqrt (1 - (0 : ℝ) ^ 2) *
          ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω'))) = θ := h1_fun
    have h2_eq :
        (fun (t : ℝ≥0) ω' ↦ (0 : ℝ) * ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω'))) = 0 :=
      h2_fun
    have hint_eq :
        (∫ s in Ioc (0 : ℝ≥0) 1,
          Real.sqrt (1 - (0 : ℝ) ^ 2) * ((1 : ℝ) * deriv (ceValue (s : ℝ)) (B_tilde s ω)) *
            Real.sqrt (ceLambdaSq (s : ℝ) (B_tilde s ω)) ∂nnvolume) =
        ∫ s in Ioc (0 : ℝ≥0) 1, θ s ω * lam (s : ℝ) (B_tilde s ω) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp [θ, lam]
    rw [h1_eq, h2_eq, hint_eq] at hω
    exact hω
  have hdiff : ∀ᵐ ω ∂P,
      hB.itoIntegral θ 1 ω + ∫ s in Ioc 0 1, θ s ω * lam (s : ℝ) (B_tilde s ω) ∂nnvolume =
        hBt.itoIntegral θ 1 ω + (1 / 2) * itoQuadVar θ 1 ω := by
    have hB0 := (hB.localItoIntegral_zero_indist hcB).ae_eq_eval 1
    have hBt0 := (hBt.localItoIntegral_zero_indist hcBt).ae_eq_eval 1
    have hB_eq := (hB.localItoIntegral_eq_itoIntegral_indist hcB hθ_bi).ae_eq_eval 1
    have hBt_eq := (hBt.localItoIntegral_eq_itoIntegral_indist hcBt hθ_bi).ae_eq_eval 1
    have hqv0 : itoQuadVar (0 : ℝ≥0 → Ω → ℝ) 1 = fun _ ↦ 0 := by
      ext ω; simp [itoQuadVar_apply]
    filter_upwards [htrue', hswap', hB0, hBt0, hB_eq, hBt_eq] with
      ω ht hs hB0ω hBt0ω hB_eqω hBt_eqω
    simp only [hqv0, mul_zero, sub_zero] at ht hs
    change hB.localItoIntegral 0 1 ω = 0 at hB0ω
    change hBt.localItoIntegral 0 1 ω = 0 at hBt0ω
    change hB.localItoIntegral θ 1 ω = hB.itoIntegral θ 1 ω at hB_eqω
    change hBt.localItoIntegral θ 1 ω = hBt.itoIntegral θ 1 ω at hBt_eqω
    rw [hB0ω, sub_zero, hBt_eqω] at ht
    rw [hBt0ω, sub_zero, hB_eqω] at hs
    linarith
  have hfin_Ioc : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hprod_lt_top : ((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P) Set.univ < ⊤ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ Set.univ) (measure_lt_top P Set.univ)
  have hprod_int1 : Integrable (fun p : ℝ≥0 × Ω ↦ θ p.1 p.2 * lam (p.1 : ℝ) (B_tilde p.1 p.2))
      ((nnvolume.restrict (Ioc 0 1)).prod P) := by
    have hsm : StronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ θ p.1 p.2 * lam (p.1 : ℝ) (B_tilde p.1 p.2)) :=
      (hθ_pred.mul hlam_pred).mono ℱ.predictable_le_prod
    have hion := IntegrableOn.of_bound (s := Set.univ) hprod_lt_top hsm.aestronglyMeasurable 3
      (.of_forall fun p ↦ ?_)
    · simpa only [integrableOn_univ] using hion
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := hθ_bdd p.1 p.2; rw [Real.norm_eq_abs] at h1
      have h2 := hlam_bdd p.1 p.2; rw [Real.norm_eq_abs] at h2
      nlinarith [abs_nonneg (θ p.1 p.2), abs_nonneg (lam (p.1 : ℝ) (B_tilde p.1 p.2))]
  have hprod_int2 : Integrable (fun p : ℝ≥0 × Ω ↦ θ p.1 p.2 ^ 2)
      ((nnvolume.restrict (Ioc 0 1)).prod P) := by
    have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ θ p.1 p.2 ^ 2) :=
      (hθ_pred.pow 2).mono ℱ.predictable_le_prod
    have hion := IntegrableOn.of_bound (s := Set.univ) hprod_lt_top hsm.aestronglyMeasurable 1
      (.of_forall fun p ↦ ?_)
    · simpa only [integrableOn_univ] using hion
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hθ_bdd p.1 p.2; rw [Real.norm_eq_abs] at h1
      nlinarith [sq_abs (θ p.1 p.2), abs_nonneg (θ p.1 p.2)]
  have hi_B : Integrable (hB.itoIntegral θ 1) P :=
    (hB.memLp_itoIntegral hcB hθ_bi 1).integrable one_le_two
  have hi_Bt : Integrable (hBt.itoIntegral θ 1) P :=
    (hBt.memLp_itoIntegral hcBt hθ_bi 1).integrable one_le_two
  have hi_lhs :
      Integrable (fun ω ↦ ∫ s in Ioc 0 1, θ s ω * lam (s : ℝ) (B_tilde s ω) ∂nnvolume) P :=
    hprod_int1.integral_prod_right
  have hi_rhs : Integrable (fun ω ↦ (1 / 2 : ℝ) * itoQuadVar θ 1 ω) P := by
    simpa only [itoQuadVar_apply] using hprod_int2.integral_prod_right.const_mul (1 / 2 : ℝ)
  have hE_eq : ∫ ω, (∫ s in Ioc 0 1, θ s ω * lam (s : ℝ) (B_tilde s ω) ∂nnvolume) ∂P =
      ∫ ω, ((1 / 2 : ℝ) * itoQuadVar θ 1 ω) ∂P := by
    have h1 := integral_congr_ae hdiff
    rw [integral_add hi_B hi_lhs, integral_add hi_Bt hi_rhs,
      hB.integral_itoIntegral_eq_zero hcB hθ_bi 1,
      hBt.integral_itoIntegral_eq_zero hcBt hθ_bi 1, zero_add, zero_add] at h1
    exact h1
  have hpt_le (s : ℝ≥0) (ω : Ω) :
      θ s ω * lam (s : ℝ) (B_tilde s ω) ≤ (1 / 2 : ℝ) * θ s ω ^ 2 := by
    dsimp only [θ]
    rw [(ceValue_hasDerivAt_y (s : ℝ) (B_tilde s ω)).deriv]
    have hlam0 : 0 ≤ lam (s : ℝ) (B_tilde s ω) := Real.sqrt_nonneg _
    have htw0 : 0 ≤ ceTimeWeight (s : ℝ) := ceTimeWeight_nonneg _
    have hden0 : 0 < 10 * ceFactor (s : ℝ) (B_tilde s ω) * (1 + (B_tilde s ω) ^ 2) := by
      have := ceFactor_pos (s : ℝ) (B_tilde s ω); positivity
    have hlhs : -(ceTimeWeight (s : ℝ) /
        (10 * ceFactor (s : ℝ) (B_tilde s ω) * (1 + (B_tilde s ω) ^ 2))) *
        lam (s : ℝ) (B_tilde s ω) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg htw0 hden0.le)) hlam0
    linarith [sq_nonneg (ceTimeWeight (s : ℝ) /
      (10 * ceFactor (s : ℝ) (B_tilde s ω) * (1 + (B_tilde s ω) ^ 2)))]
  have hdiff_nn : 0 ≤ᵐ[(nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P]
      fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * θ p.1 p.2 ^ 2 - θ p.1 p.2 * lam (p.1 : ℝ) (B_tilde p.1 p.2) :=
    .of_forall fun p ↦ sub_nonneg.mpr (hpt_le p.1 p.2)
  have hdiff_int : Integrable
      (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * θ p.1 p.2 ^ 2 - θ p.1 p.2 * lam (p.1 : ℝ) (B_tilde p.1 p.2))
      ((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P) :=
    (hprod_int2.const_mul (1 / 2 : ℝ)).sub hprod_int1
  have hdiff_zero : ∫ p : ℝ≥0 × Ω, ((1 / 2 : ℝ) * θ p.1 p.2 ^ 2 -
      θ p.1 p.2 * lam (p.1 : ℝ) (B_tilde p.1 p.2))
      ∂((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P) = 0 := by
    rw [integral_sub (hprod_int2.const_mul (1 / 2 : ℝ)) hprod_int1,
      integral_prod_symm _ (hprod_int2.const_mul (1 / 2 : ℝ)),
      integral_prod_symm _ hprod_int1]
    have hA : (∫ ω, ∫ s in Ioc 0 1, (1 / 2 : ℝ) * θ s ω ^ 2 ∂nnvolume ∂P) =
        ∫ ω, ((1 / 2 : ℝ) * itoQuadVar θ 1 ω) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      have hconst : (∫ s in Ioc 0 1, (1 / 2 : ℝ) * θ s ω ^ 2 ∂nnvolume) =
          (1 / 2 : ℝ) * ∫ s in Ioc 0 1, θ s ω ^ 2 ∂nnvolume :=
        integral_const_mul (1 / 2 : ℝ) (fun s ↦ θ s ω ^ 2)
      rw [hconst, itoQuadVar_apply]
    rw [hA, hE_eq, sub_self]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  have hpos_set : (0 : ℝ≥0∞) < ((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P)
      (Set.Ioo (0 : ℝ≥0) 1 ×ˢ Set.univ) := by
    have hsub : Set.Ioc (1 / 4 : ℝ≥0) (3 / 4 : ℝ≥0) ×ˢ (Set.univ : Set Ω) ⊆
        Set.Ioo (0 : ℝ≥0) 1 ×ˢ Set.univ := by
      rintro ⟨s, ω⟩ ⟨hs, hω⟩
      exact ⟨⟨lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 4) hs.1,
        lt_of_le_of_lt hs.2 (by norm_num : (3 / 4 : ℝ≥0) < 1)⟩, hω⟩
    have hinter : Set.Ioc (1 / 4 : ℝ≥0) (3 / 4 : ℝ≥0) ∩ Set.Ioc (0 : ℝ≥0) 1 =
        Set.Ioc (1 / 4 : ℝ≥0) (3 / 4 : ℝ≥0) := by
      ext x
      refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
      refine ⟨lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 4) hx.1, hx.2.trans ?_⟩
      change ((3 / 4 : ℝ≥0) : ℝ) ≤ (1 : ℝ≥0)
      norm_num
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc, hinter,
      TauCeti.nnvolume_Ioc, measure_univ, mul_one, ENNReal.coe_pos]
    norm_num
  have hdisj : ∃ p ∈ Set.Ioo (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set Ω),
      (1 / 2 : ℝ) * θ p.1 p.2 ^ 2 - θ p.1 p.2 * lam (p.1 : ℝ) (B_tilde p.1 p.2) = 0 := by
    by_contra hnone
    push Not at hnone
    have hmem : ∀ᵐ p ∂((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P),
        p ∉ Set.Ioo (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set Ω) := by
      filter_upwards [hae_zero] with p hp hpin
      exact hnone p hpin hp
    rw [ae_iff] at hmem
    have hle : ((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P)
        (Set.Ioo (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set Ω)) ≤ 0 := by
      calc _ ≤ ((nnvolume.restrict (Ioc (0 : ℝ≥0) 1)).prod P)
            {p | ¬p ∉ Set.Ioo (0 : ℝ≥0) 1 ×ˢ (Set.univ : Set Ω)} := by
              refine measure_mono fun p hp ↦ ?_; exact not_not.mpr hp
        _ = 0 := hmem
    exact (not_le_of_gt hpos_set) hle
  obtain ⟨⟨s, ω⟩, ⟨hs, -⟩, hp0⟩ := hdisj
  have hθ_neg : θ s ω < 0 := by
    dsimp only [θ]
    rw [(ceValue_hasDerivAt_y (s : ℝ) (B_tilde s ω)).deriv]
    refine neg_lt_zero.mpr (div_pos (ceTimeWeight_pos_of_ne_one (NNReal.coe_lt_coe.mpr hs.2).ne)
      (by have := ceFactor_pos (s : ℝ) (B_tilde s ω); positivity))
  have hlam_pos : 0 < lam (s : ℝ) (B_tilde s ω) :=
    Real.sqrt_pos.mpr (by linarith [(ceLambdaSq_bounds (s : ℝ) (B_tilde s ω)).1])
  have h1 : θ s ω * lam (s : ℝ) (B_tilde s ω) < 0 := mul_neg_of_neg_of_pos hθ_neg hlam_pos
  have h2 : 0 ≤ (1 / 2 : ℝ) * θ s ω ^ 2 := by positivity
  linarith

private structure CESetup where
  Ω : Type
  mΩ : MeasurableSpace Ω
  ℱ : Filtration ℝ≥0 mΩ
  P : Measure Ω
  B : ℝ≥0 → Ω → ℝ
  B_tilde : ℝ≥0 → Ω → ℝ
  hBB : IsFilteredIndepPreBrownian ℱ (![B, B_tilde] : Fin 2 → ℝ≥0 → Ω → ℝ) P
  hcB_all : ∀ ω : Ω, Continuous (fun t ↦ B t ω)
  hcBt_all : ∀ ω : Ω, Continuous (fun t ↦ B_tilde t ω)

private lemma exists_ceSetup : Nonempty CESetup := by
  let Ω : Type := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let X := piGluedWienerProcess (Fin 2)
  let B : ℝ≥0 → Ω → ℝ := X 0
  let B_tilde : ℝ≥0 → Ω → ℝ := X 1
  let hind := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  let ℱ : Filtration ℝ≥0 inferInstance :=
    Filtration.natural (fun u ω i ↦ X i u ω) fun u ↦
      (measurable_pi_iff.mpr fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hvec : (![B, B_tilde] : Fin 2 → ℝ≥0 → Ω → ℝ) = X := by
    ext i t ω; fin_cases i <;> rfl
  have hBB : IsFilteredIndepPreBrownian ℱ (![B, B_tilde] : Fin 2 → ℝ≥0 → Ω → ℝ) P := by
    rw [hvec]; exact hind
  exact ⟨⟨Ω, inferInstance, ℱ, P, B, B_tilde, hBB,
    fun ω ↦ continuous_gluedWienerProcess (ω 0),
    fun ω ↦ continuous_gluedWienerProcess (ω 1)⟩⟩

private lemma isStronglyPredictable_comp_time_process {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun t ω ↦ g ((t : ℝ), X t ω)) := by
  have htime_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ NNReal.continuous_coe)
  have hpair : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), X p.1 p.2)) :=
    StronglyMeasurable.prodMk (m := ℱ.predictable) htime_pred hX_pred
  exact hg.comp_stronglyMeasurable hpair

private lemma ceLam_props {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {B_tilde : ℝ≥0 → Ω → ℝ}
    (hBt_pred : IsStronglyPredictable ℱ B_tilde) :
    IsStronglyPredictable ℱ (fun t ω ↦ Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))) ∧
    BrownianIntegrable ℱ P (fun t ω ↦ Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))) ∧
    ∀ t : ℝ≥0, ∀ ω : Ω, ‖Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))‖ ≤ 3 := by
  have hlam_cont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (ceLambdaSq p.1 p.2)) :=
    continuous_ceLambdaSq.sqrt
  have hlam_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))) :=
    isStronglyPredictable_comp_time_process hBt_pred hlam_cont
  have hlam_bdd : ∀ t : ℝ≥0, ∀ ω : Ω,
      ‖Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω))‖ ≤ 3 := fun t ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbd := (ceLambdaSq_bounds (t : ℝ) (B_tilde t ω)).2
    have h9 : Real.sqrt (ceLambdaSq (t : ℝ) (B_tilde t ω)) ≤ Real.sqrt 9 :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt 9 = (3 : ℝ) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h9.trans_eq hsq
  exact ⟨hlam_pred, brownianIntegrable_of_isStronglyPredictable_bdd hlam_pred 3 hlam_bdd, hlam_bdd⟩

private lemma ceTheta_props {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {B_tilde : ℝ≥0 → Ω → ℝ}
    (hBt_pred : IsStronglyPredictable ℱ B_tilde) :
    IsStronglyPredictable ℱ (fun t ω ↦ deriv (ceValue (t : ℝ)) (B_tilde t ω)) ∧
    BrownianIntegrable ℱ P (fun t ω ↦ deriv (ceValue (t : ℝ)) (B_tilde t ω)) ∧
    ∀ t : ℝ≥0, ∀ ω : Ω, ‖deriv (ceValue (t : ℝ)) (B_tilde t ω)‖ ≤ 1 := by
  have hdy_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (ceValue p.1) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (ceValue p.1) p.2) =
        fun p : ℝ × ℝ ↦ -(ceTimeWeight p.1 / (10 * ceFactor p.1 p.2 * (1 + p.2 ^ 2))) := by
      ext ⟨t, y⟩; exact (ceValue_hasDerivAt_y t y).deriv
    rw [heq]
    refine (Continuous.div (contDiff_ceTimeWeight.continuous.comp continuous_fst)
      ((continuous_const.mul contDiff_ceFactor.continuous).mul
        (continuous_const.add (continuous_snd.pow 2)))
      fun p ↦ ?_).neg
    have h1 := ceFactor_pos p.1 p.2
    have h2 : 0 < 1 + p.2 ^ 2 := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1.ne') h2.ne'
  have hθ_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ deriv (ceValue (t : ℝ)) (B_tilde t ω)) :=
    isStronglyPredictable_comp_time_process hBt_pred hdy_cont
  have hθ_bdd : ∀ t : ℝ≥0, ∀ ω : Ω,
      ‖deriv (ceValue (t : ℝ)) (B_tilde t ω)‖ ≤ 1 := fun t ω ↦ by
    have hden_pos : 0 < 10 * ceFactor (t : ℝ) (B_tilde t ω) * (1 + (B_tilde t ω) ^ 2) := by
      have := ceFactor_pos (t : ℝ) (B_tilde t ω); positivity
    rw [(ceValue_hasDerivAt_y (t : ℝ) (B_tilde t ω)).deriv, Real.norm_eq_abs, abs_neg,
      abs_div, abs_of_nonneg (ceTimeWeight_nonneg _), abs_of_pos hden_pos, div_le_one hden_pos]
    have h1 := ceTimeWeight_lt_one (t : ℝ)
    have h2 : (8 : ℝ) ≤ 10 * ceFactor (t : ℝ) (B_tilde t ω) := by
      linarith [(ceFactor_bounds (t : ℝ) (B_tilde t ω)).1]
    have h3 : (1 : ℝ) ≤ 1 + (B_tilde t ω) ^ 2 := by nlinarith [sq_nonneg (B_tilde t ω)]
    nlinarith
  exact ⟨hθ_pred, brownianIntegrable_of_isStronglyPredictable_bdd hθ_pred 1 hθ_bdd, hθ_bdd⟩

private lemma hobsonPDE_swapped_rho_of_fields {Ω : Type} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBB : IsFilteredIndepPreBrownian ℱ (![B, B_tilde] : Fin 2 → ℝ≥0 → Ω → ℝ) P)
    (hcB_all : ∀ ω : Ω, Continuous (fun t ↦ B t ω))
    (hcBt_all : ∀ ω : Ω, Continuous (fun t ↦ B_tilde t ω)) :
    let lam : ℝ → ℝ → ℝ := fun t y ↦ Real.sqrt (ceLambdaSq t y)
    IsItoProcess ℱ (correlatedBMCoord 0 ![B, B_tilde]) P B_tilde
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) ∧
    (∀ᵐ ω ∂P, B_tilde 0 ω = 0) ∧
    IsHobsonPDESolution (fun _ _ ↦ 0) (fun _ _ ↦ 1) lam 0 1 ceValue ∧
    BrownianIntegrable ℱ P (fun t ω ↦ lam (t : ℝ) (B_tilde t ω)) ∧
    BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ (1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω)) ∧
    ¬ SatisfiesHobsonEquation (hBB.coord_isFilteredPreBrownianReal 0)
        (hBB.coord_isFilteredPreBrownianReal 1)
        (fun t ω ↦ lam (t : ℝ) (B_tilde t ω))
        (fun t ω ↦ (0 : ℝ) * ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω)))
        (fun t ω ↦ Real.sqrt (1 - (0 : ℝ) ^ 2) *
          ((1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω)))
        1 (ceValue 0 0) := by
  have : IsProbabilityMeasure P := hBB.isProbabilityMeasure
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcB_all
  have hcBt : ∀ᵐ ω ∂P, Continuous (fun t ↦ B_tilde t ω) := .of_forall hcBt_all
  have hBt : IsFilteredPreBrownianReal ℱ B_tilde P := hBB.coord_isFilteredPreBrownianReal 1
  have hW_eq : correlatedBMCoord 0 ![B, B_tilde] = B_tilde := by
    ext t ω; simp [correlatedBMCoord_apply]
  have hBt_adap : StronglyAdapted ℱ B_tilde :=
    fun t ↦ (hBt.adapted t).stronglyMeasurable
  have hBt_pred : IsStronglyPredictable ℱ B_tilde :=
    hBt_adap.isStronglyPredictable_of_continuous hcBt_all
  have hW_ito : IsItoProcess ℱ (correlatedBMCoord 0 ![B, B_tilde])
      P B_tilde (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
    rw [hW_eq]
    exact IsItoProcess.of_brownian hBt hcBt hBt_pred
  obtain ⟨hlam_pred, hlam_bi, hlam_bdd⟩ := ceLam_props (P := P) hBt_pred
  obtain ⟨hθ_pred, hθ_bi, hθ_bdd⟩ := ceTheta_props (P := P) hBt_pred
  have hθ_bi' : BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ (1 : ℝ) * deriv (ceValue (t : ℝ)) (B_tilde t ω)) := by
    simpa only [one_mul] using hθ_bi
  have hBt0_ae : ∀ᵐ ω ∂P, B_tilde 0 ω = 0 := hBt.eval_zero_ae_eq_zero
  have hcontra := hobsonPDE_swapped_rho_contradiction hBB hcB hcBt hW_ito hlam_pred hlam_bi
    hlam_bdd hθ_pred hθ_bi hθ_bdd
  exact ⟨hW_ito, hBt0_ae, isHobsonPDESolution_ceValue, hlam_bi, hθ_bi', hcontra⟩

/-- Counterexample to the swapped Proposition 6.1 formula (`Sonin_03.01.2025.tex:427`):
on canonical planar Wiener space (`Fin 2 → ℕ → C(I, ℝ)`) with horizon $T = 1$, correlation
$\rho = 0$ ($\bar{\rho} = 1$), continuous coefficients $\alpha = 0$, $\beta = 1$, $\lambda$,
$Y_t = W_t = \tilde{B}_t$, and the explicit smooth bounded solution $f$ constructed above
(`IsHobsonPDESolution`), the swapped controls
$\xi_{\mathrm{swap}}(t, \omega) := \rho \beta(t, Y_t) f'(t, Y_t) = 0$ and
$H_{\mathrm{swap}}(t, \omega) := \bar{\rho} \beta(t, Y_t) f'(t, Y_t) = f'(t, Y_t)$ violate
`SatisfiesHobsonEquation`, whereas `hobsonPDE_yields_hobsonEquation` confirms that
$(H, \xi) = (\rho\beta f', \bar{\rho}\beta f')$ solves it. -/
theorem hobsonPDE_swapped_rho_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B B_tilde : ℝ≥0 → Ω → ℝ)
      (hBB : IsFilteredIndepPreBrownian ℱ (![B, B_tilde] : Fin 2 → ℝ≥0 → Ω → ℝ) P)
      (α β lam : ℝ → ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ → ℝ),
      Continuous (Function.uncurry α) ∧
      Continuous (Function.uncurry β) ∧
      Continuous (Function.uncurry lam) ∧
      IsItoProcess ℱ (correlatedBMCoord 0 ![B, B_tilde]) P Y
        (fun t ω ↦ α (t : ℝ) (Y t ω)) (fun t ω ↦ β (t : ℝ) (Y t ω)) ∧
      (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
      IsHobsonPDESolution α β lam 0 1 f ∧
      BrownianIntegrable ℱ P (fun t ω ↦ lam (t : ℝ) (Y t ω)) ∧
      BrownianIntegrable ℱ P (fun t ω ↦ β (t : ℝ) (Y t ω) * deriv (f (t : ℝ)) (Y t ω)) ∧
      ¬ SatisfiesHobsonEquation (hBB.coord_isFilteredPreBrownianReal 0)
          (hBB.coord_isFilteredPreBrownianReal 1)
          (fun t ω ↦ lam (t : ℝ) (Y t ω))
          (fun t ω ↦ (0 : ℝ) * (β (t : ℝ) (Y t ω) * deriv (f (t : ℝ)) (Y t ω)))
          (fun t ω ↦ Real.sqrt (1 - (0 : ℝ) ^ 2) *
            (β (t : ℝ) (Y t ω) * deriv (f (t : ℝ)) (Y t ω)))
          1 (f 0 0) := by
  obtain ⟨⟨Ω, mΩ, ℱ, P, B, B_tilde, hBB, hcB_all, hcBt_all⟩⟩ := exists_ceSetup
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    hobsonPDE_swapped_rho_of_fields hBB hcB_all hcBt_all
  exact ⟨Ω, mΩ, ℱ, P, B, B_tilde, hBB, (fun _ _ ↦ 0), (fun _ _ ↦ 1),
    (fun t y ↦ Real.sqrt (ceLambdaSq t y)), B_tilde, ceValue,
    continuous_const, continuous_const, continuous_ceLambdaSq.sqrt, h1, h2, h3, h4, h5, h6⟩

/-! ### 3. Section 7 (`Sonin_03.01.2025.tex:478`): Wrong Sign of `(T - t)` in `f(t)` -/

/-- Counterexample to the printed closed-form formula at `Sonin_03.01.2025.tex:478`:
whenever $\kappa \ne 0$, $2 t \ne T$, and $2\mu + \kappa T \ne 0$, the printed expression
$f_{\mathrm{err}}(t) = \frac{(\mu + \kappa(T - t))^3 - \mu^3}{6\sigma^2\kappa}$ fails the reduced
Hobson ODE $\dot{f}(t) + \frac{1}{2}\lambda(t)^2 = 0$, whereas `expOUValueFn p T t` solves it
identically (`expOUValueFn_solves_reduced_ode`). -/
theorem expOUValueFn_printed_formula_counterexample (p : ExpOUParams) (hκ : p.κ ≠ 0)
    {T t : ℝ} (ht : 2 * t ≠ T) (hμ : 2 * p.μ + p.κ * T ≠ 0) :
    let f_err : ℝ → ℝ := fun s ↦ ((p.μ + p.κ * (T - s)) ^ 3 - p.μ ^ 3) / (6 * p.σ ^ 2 * p.κ)
    deriv f_err t + (1 / 2 : ℝ) * expOUMarketPriceOfRisk p t ^ 2 ≠ 0 := by
  intro f_err
  have hinner : HasDerivAt (fun s : ℝ ↦ p.μ + p.κ * (T - s)) (-p.κ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
    simpa using (h1.const_mul p.κ).const_add p.μ
  have hF : HasDerivAt f_err (-((p.μ + p.κ * (T - t)) ^ 2 / (2 * p.σ ^ 2))) t := by
    have hpow := ((hinner.fun_pow 3).sub_const (p.μ ^ 3)).div_const (6 * p.σ ^ 2 * p.κ)
    refine hpow.congr_deriv ?_
    have hσ : p.σ ≠ 0 := p.sigma_ne_zero
    field_simp
    ring
  rw [hF.deriv]
  simp only [expOUMarketPriceOfRisk_apply]
  have hσ : p.σ ≠ 0 := p.sigma_ne_zero
  have hdiff : -((p.μ + p.κ * (T - t)) ^ 2 / (2 * p.σ ^ 2)) +
      (1 / 2 : ℝ) * ((p.μ + p.κ * t) / p.σ) ^ 2 =
      p.κ * (2 * t - T) * (2 * p.μ + p.κ * T) / (2 * p.σ ^ 2) := by
    field_simp
    ring
  rw [hdiff]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hκ (sub_ne_zero.mpr ht)) hμ) (by positivity)

end Papers.arxiv_2501_02396
end
