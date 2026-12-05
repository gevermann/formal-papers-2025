module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussianHalfMoment
public import Papers.arxiv_2505_14713.MarginalFunctions

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2505_14713.DeformedFunctions
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Marginal Moment Scaling, Ordering Reversal, and Hypergeometric Moment Bounds

Formalization of Sections 3.2–3.3 and Appendices B–C of `arXiv:2505.14713v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): Theorem 2 (Eqs. 27–28, 65–68), Remark
L794–796 refutation, Section 3.3 `μ ≥ 0` anti-monotonicity & boundary `μ < 0` reversal
(confirming the explicit `L825–826` caveat), Theorem 3 (Eqs. 29a–c, 30a–b, generalized from
`μ > 0` at `L832` to all `μ : ℝ`), and evaluation at `(2, 1, 0, 1)`.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Sections 3.2–3.3 (L764–900) and Appendices B–C (L1979–2155).

## Formalization notes

* Remark `On moment scaling` (L794–796): `m_{X;ℓ}(κ; μ, σ) / m_{X;ℓ}(0; μ, σ) → 0` for
  `κ ≠ 0, σ ≠ 0` (`kappaLogNormalMoment_div_logNormal_tendsto_zero`,
  `not_tendsto_kappaLogNormalMoment_div_logNormal_one`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Nat NNReal Topology Papers.arxiv_2505_14713

namespace Papers.arxiv_2505_14713

/-! ### 1. Moment Integrability, Integral Representations, and Scaling (Theorem 2) -/

private lemma nnreal_coe_sq_ne_zero {v : ℝ≥0} {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) (hσ : σ ≠ 0) :
    v ≠ 0 := fun h ↦ hσ (sq_eq_zero_iff.mp (by rw [← hv, h, NNReal.coe_zero]))

private lemma integrable_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal μ v) :=
  (memLp_id_gaussianReal 2 (μ := μ) (v := v)).integrable_sq.congr (ae_of_all _ fun _ ↦ by simp)

private lemma kappaExp_abs_param (κ y : ℝ) : Real.kappaExp |κ| y = Real.kappaExp κ y := by
  rcases le_or_gt 0 κ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.kappaExp_neg_param]

private lemma kappaExp_pow_le_one_add_exp {κ : ℝ} (hκ : 0 < κ) (ℓ : ℕ) (y : ℝ) :
    Real.kappaExp κ y ^ ℓ ≤ 1 + (4 ^ (1 / κ)) ^ ℓ * Real.exp (((ℓ : ℝ) / 2) * y) := by
  rcases le_or_gt y 0 with hy | hy
  · have h1 : Real.kappaExp κ y ≤ 1 := by
      simpa [Real.kappaExp_zero_right] using (Real.strictMono_kappaExp κ).monotone hy
    linarith [pow_le_one₀ (n := ℓ) (Real.kappaExp_pos κ y).le h1,
      show 0 ≤ (4 ^ (1 / κ)) ^ ℓ * Real.exp (((ℓ : ℝ) / 2) * y) by positivity]
  · have hsqrt : √(1 + κ ^ 2 * y ^ 2) ≤ 1 + κ * y :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hκ.le hy.le]⟩
    have hadd : √(1 + κ ^ 2 * y ^ 2) + κ * y ≤ 4 * Real.exp ((κ / 2) * y) := by
      linarith [Real.add_one_le_exp ((κ / 2) * y)]
    have hle : Real.kappaExp κ y ≤ 4 ^ (1 / κ) * Real.exp (y / 2) := by
      rw [Real.kappaExp_of_ne_zero hκ.ne']
      refine (Real.rpow_le_rpow (by positivity) hadd (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 2; field_simp [hκ.ne']
    have hpow := pow_le_pow_left₀ (Real.kappaExp_pos κ y).le hle ℓ
    rw [mul_pow, ← Real.exp_nat_mul, show (ℓ : ℝ) * (y / 2) = ((ℓ : ℝ) / 2) * y by ring] at hpow
    linarith

private lemma integrable_kappaExp_pow_var (κ μ : ℝ) (v : ℝ≥0) (ℓ : ℕ) :
    Integrable (fun y : ℝ ↦ Real.kappaExp κ y ^ ℓ) (gaussianReal μ v) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [show (fun y : ℝ ↦ Real.kappaExp 0 y ^ ℓ) = fun y : ℝ ↦ Real.exp ((ℓ : ℝ) * y) from
      funext fun y ↦ by rw [Real.kappaExp_zero_left, ← Real.exp_nat_mul]]
    exact integrable_exp_mul_gaussianReal (ℓ : ℝ)
  · rw [show (fun y : ℝ ↦ Real.kappaExp κ y ^ ℓ) = fun y : ℝ ↦ Real.kappaExp |κ| y ^ ℓ from
      funext fun y ↦ by rw [kappaExp_abs_param]]
    refine ((integrable_const (1 : ℝ)).add ((integrable_exp_mul_gaussianReal
      ((ℓ : ℝ) / 2)).const_mul ((4 ^ (1 / |κ|)) ^ ℓ))).mono' (by fun_prop)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Real.kappaExp_pos |κ| y).le ℓ)]
    exact kappaExp_pow_le_one_add_exp (abs_pos.mpr hκ) ℓ y

/-- Integrability of `y ↦ (Real.kappaExp κ y) ^ ℓ` under `gaussianReal μ ⟨σ ^ 2, _⟩`. -/
theorem integrable_kappaExp_pow_gaussianReal (κ μ σ : ℝ) (ℓ : ℕ) :
    Integrable (fun y : ℝ ↦ Real.kappaExp κ y ^ ℓ) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
  integrable_kappaExp_pow_var κ μ ⟨σ ^ 2, sq_nonneg σ⟩ ℓ

/-- Integrability of `x ↦ x ^ ℓ` under `kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ` for all `ℓ`. -/
theorem integrable_pow_kappaLogNormalMeasure (κ μ σ : ℝ) (ℓ : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ ℓ) (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change Integrable (fun x : ℝ ↦ x ^ ℓ) (kappaLogNormalMeasure μ v κ)
  rw [kappaLogNormalMeasure_def, integrable_map_measure (by fun_prop)
    (Real.measurable_kappaExp κ).aemeasurable]; exact integrable_kappaExp_pow_var κ μ v ℓ

/-- Expectation of `X ^ ℓ` for a κ-lognormal random variable equals `kappaLogNormalMoment`. -/
theorem integral_pow_of_isKappaLogNormalRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {κ μ σ : ℝ} (hX : IsKappaLogNormalRV X P μ ⟨σ ^ 2, sq_nonneg σ⟩ κ)
    (ℓ : ℕ) : ∫ ω, X ω ^ ℓ ∂P = kappaLogNormalMoment ℓ κ μ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change IsKappaLogNormalRV X P μ v κ at hX
  rw [isKappaLogNormalRV_iff] at hX; rw [kappaLogNormalMoment_def]
  change _ = ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ v κ
  rw [← hX.integral_comp (f := fun x : ℝ ↦ x ^ ℓ) (by fun_prop)]; rfl

/-- Pullback formula expressing `kappaLogNormalMoment ℓ κ μ σ` as `E[(exp_κ Y)^ℓ]`. -/
theorem kappaLogNormalMoment_eq_integral_kappaExp_pow (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMoment ℓ κ μ σ =
      ∫ y, Real.kappaExp κ y ^ ℓ ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; rw [kappaLogNormalMoment_def]
  change ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ v κ = ∫ y, Real.kappaExp κ y ^ ℓ ∂gaussianReal μ v
  rw [kappaLogNormalMeasure_def,
    integral_map (Real.measurable_kappaExp κ).aemeasurable (by fun_prop)]

/-- Gaussian expectation formula `E[exp_{κ/ℓ}(ℓ Y)]` when `ℓ ≠ 0` (Theorem 2). -/
theorem kappaLogNormalMoment_eq_integral_gaussianReal (κ μ σ : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMoment ℓ κ μ σ =
      ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := kappaLogNormalMoment_eq_integral_kappaExp_pow ℓ κ μ σ
  change _ = ∫ y, Real.kappaExp κ y ^ ℓ ∂gaussianReal μ v at h
  change _ = ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∂gaussianReal μ v
  rw [h]; exact integral_congr_ae (ae_of_all _ fun y ↦ Real.kappaExp_pow κ hℓ y)

/-- Integral representation against the Gaussian PDF (Theorem 2, Eq. 27). -/
theorem kappaLogNormalMoment_eq_integral_gaussianPDFReal (κ μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMoment ℓ κ μ σ =
      ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := kappaLogNormalMoment_eq_integral_gaussianReal κ μ σ hℓ
  change _ = ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∂gaussianReal μ v at h
  change _ = ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ v y
  rw [h, integral_gaussianReal_eq_integral_smul (nnreal_coe_sq_ne_zero rfl hσ.ne')]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Positive half-line PDF integral representation `∫_0^∞ x^ℓ f_X(x) dx`
(Theorem 2, Eq. 27; Appendix B, Eq. 67). -/
theorem kappaLogNormalMoment_eq_integral_Ioi_pdf (ℓ : ℕ) (κ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    kappaLogNormalMoment ℓ κ μ σ =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ℓ * kappaLogNormalPDFReal μ σ κ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hd := kappaLogNormalMeasure_eq_withDensity μ hσ κ
  change kappaLogNormalMeasure μ v κ = _ at hd
  rw [kappaLogNormalMoment_def]; change ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ v κ = _
  rw [hd, integral_withDensity_eq_integral_toReal_smul (measurable_kappaLogNormalPDF μ σ κ)
      (ae_of_all _ fun x ↦ by rw [kappaLogNormalPDF_def]; exact ENNReal.ofReal_lt_top),
    show (fun x : ℝ ↦ (kappaLogNormalPDF μ σ κ x).toReal • x ^ ℓ) = fun x : ℝ ↦ x ^ ℓ *
      kappaLogNormalPDFReal μ σ κ x from funext fun x ↦ by
        rw [smul_eq_mul, toReal_kappaLogNormalPDF μ hσ.le κ x, mul_comm]]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [Set.mem_Ioi, not_lt] at hx; rw [kappaLogNormalPDFReal_of_nonpos μ σ κ hx, mul_zero]).symm

/-- **Moment scaling relation** (Theorem 2, Eq. 28):
`m_{X;ℓ}(κ; μ, σ) = m_{X;1}(κ / ℓ; ℓ μ, ℓ σ)` for `ℓ ≠ 0`. -/
theorem kappaLogNormalMoment_scaling (κ μ σ : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMoment ℓ κ μ σ =
      kappaLogNormalMoment 1 (κ / ℓ) ((ℓ : ℝ) * μ) ((ℓ : ℝ) * σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let v' : ℝ≥0 := ⟨((ℓ : ℝ) * σ) ^ 2, sq_nonneg ((ℓ : ℝ) * σ)⟩
  have h1 := kappaLogNormalMoment_eq_integral_gaussianReal κ μ σ hℓ
  have h2 := kappaLogNormalMoment_eq_integral_gaussianReal (κ / ℓ) ((ℓ : ℝ) * μ) ((ℓ : ℝ) * σ)
    Nat.one_ne_zero
  change _ = ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∂gaussianReal μ v at h1
  change _ = ∫ y, Real.kappaExp (κ / ℓ / ↑(1 : ℕ)) (↑(1 : ℕ) * y) ∂gaussianReal ((ℓ : ℝ) * μ) v'
    at h2
  have hvar : NNReal.mk ((ℓ : ℝ) ^ 2) (sq_nonneg _) * v = v' :=
    NNReal.eq (by rw [NNReal.coe_mul, NNReal.coe_mk]; change (ℓ : ℝ) ^ 2 * σ ^ 2 = ((ℓ : ℝ) * σ) ^ 2
                  ring)
  rw [h1, h2, ← show (gaussianReal μ v).map ((ℓ : ℝ) * ·) = gaussianReal ((ℓ : ℝ) * μ) v' by
      rw [gaussianReal_map_const_mul, hvar], integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)

/-- Order-`0` moment equals `1`. -/
@[simp]
theorem kappaLogNormalMoment_zero_order (κ μ σ : ℝ) : kappaLogNormalMoment 0 κ μ σ = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [kappaLogNormalMoment_def]; change ∫ x, x ^ 0 ∂kappaLogNormalMeasure μ v κ = 1; simp

/-- At `κ = 0`, `kappaLogNormalMoment ℓ 0 μ σ = Real.exp (ℓ * μ + ℓ ^ 2 * σ ^ 2 / 2)`. -/
@[simp]
theorem kappaLogNormalMoment_zero_param (ℓ : ℕ) (μ σ : ℝ) :
    kappaLogNormalMoment ℓ 0 μ σ = Real.exp ((ℓ : ℝ) * μ + (ℓ : ℝ) ^ 2 * σ ^ 2 / 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [kappaLogNormalMoment_def]; change ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ v 0 = _
  rw [kappaLogNormalMeasure_zero, TauCeti.Probability.integral_pow_logNormalMeasure μ v ℓ]; rfl

/-- Parameter parity `kappaLogNormalMoment ℓ (-κ) μ σ = kappaLogNormalMoment ℓ κ μ σ`. -/
theorem kappaLogNormalMoment_neg_param (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMoment ℓ (-κ) μ σ = kappaLogNormalMoment ℓ κ μ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; rw [kappaLogNormalMoment_def, kappaLogNormalMoment_def]
  change ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ v (-κ) = ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ v κ
  rw [kappaLogNormalMeasure_neg_param]

private lemma kappaLogNormalMoment_abs_param (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMoment ℓ |κ| μ σ = kappaLogNormalMoment ℓ κ μ σ := by
  rcases le_or_gt 0 κ with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h,
    kappaLogNormalMoment_neg_param]]

/-- Strict positivity of every κ-lognormal moment `m_{X;ℓ}(κ; μ, σ) > 0`. -/
theorem kappaLogNormalMoment_pos (ℓ : ℕ) (κ μ σ : ℝ) : 0 < kappaLogNormalMoment ℓ κ μ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := kappaLogNormalMoment_eq_integral_kappaExp_pow ℓ κ μ σ
  change _ = ∫ y, Real.kappaExp κ y ^ ℓ ∂gaussianReal μ v at h
  have hpos : ∀ y : ℝ, 0 < Real.kappaExp κ y ^ ℓ := fun y ↦ pow_pos (Real.kappaExp_pos κ y) ℓ
  rw [h, integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (hpos y).le)
      (integrable_kappaExp_pow_var κ μ v ℓ),
    show Function.support (fun y : ℝ ↦ Real.kappaExp κ y ^ ℓ) = Set.univ from by
      ext y; simp [(hpos y).ne']]
  simp

/-- Refutation of Remark (L794–796): for every `κ ≠ 0` and `σ ≠ 0`,
`kappaLogNormalMoment ℓ κ μ σ / kappaLogNormalMoment ℓ 0 μ σ → 0` as `ℓ → ∞`. -/
theorem kappaLogNormalMoment_div_logNormal_tendsto_zero (μ : ℝ) {σ κ : ℝ} (hσ : σ ≠ 0)
    (hκ : κ ≠ 0) :
    Tendsto (fun ℓ : ℕ ↦ kappaLogNormalMoment ℓ κ μ σ / kappaLogNormalMoment ℓ 0 μ σ)
      atTop (𝓝 0) := by
  set C : ℝ := 4 ^ (1 / |κ|); have hC_pos : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hupper_m (ℓ : ℕ) : kappaLogNormalMoment ℓ κ μ σ ≤
      1 + C ^ ℓ * Real.exp (((ℓ : ℝ) / 2) * μ + ((ℓ : ℝ) / 2) ^ 2 * σ ^ 2 / 2) := by
    have h1 := kappaLogNormalMoment_eq_integral_kappaExp_pow ℓ |κ| μ σ
    change _ = ∫ y, Real.kappaExp |κ| y ^ ℓ ∂gaussianReal μ v at h1
    refine (kappaLogNormalMoment_abs_param ℓ κ μ σ ▸ h1 ▸ integral_mono
      (integrable_kappaExp_pow_var |κ| μ v ℓ) ((integrable_const (1 : ℝ)).add
        ((integrable_exp_mul_gaussianReal ((ℓ : ℝ) / 2)).const_mul (C ^ ℓ)))
      (kappaExp_pow_le_one_add_exp (abs_pos.mpr hκ) ℓ)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrable_const (1 : ℝ))
        ((integrable_exp_mul_gaussianReal ((ℓ : ℝ) / 2)).const_mul (C ^ ℓ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := μ) (v := v)) ((ℓ : ℝ) / 2)
    simp only [mgf, id_eq] at hmgf; rw [hmgf, show (v : ℝ) = σ ^ 2 from rfl]
    congr 2; congr 1; ring
  have hquad (a b : ℝ) (ha : 0 < a) :
      Tendsto (fun ℓ : ℕ ↦ Real.exp (-a * (ℓ : ℝ) ^ 2 + b * (ℓ : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (by
      rw [show (fun ℓ : ℕ ↦ -a * (ℓ : ℝ) ^ 2 + b * (ℓ : ℝ)) =
          fun ℓ : ℕ ↦ (ℓ : ℝ) * (-a * (ℓ : ℝ) + b) from funext fun ℓ ↦ by ring]
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atBot₀ (by
        simpa [neg_mul] using tendsto_atBot_add_const_right atTop b
          (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
            ha))))
  have hlim :
      Tendsto (fun ℓ : ℕ ↦
        Real.exp (-(σ ^ 2 / 2) * (ℓ : ℝ) ^ 2 + (-μ) * (ℓ : ℝ)) +
          Real.exp (-(3 * σ ^ 2 / 8) * (ℓ : ℝ) ^ 2 + (Real.log C - μ / 2) * (ℓ : ℝ)))
        atTop (𝓝 0) := by
    simpa only [add_zero] using (hquad (σ ^ 2 / 2) (-μ) (by positivity)).add
      (hquad (3 * σ ^ 2 / 8) (Real.log C - μ / 2) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ℓ ↦ div_nonneg (kappaLogNormalMoment_pos ℓ κ μ σ).le
      (kappaLogNormalMoment_pos ℓ 0 μ σ).le)
    (Eventually.of_forall fun ℓ ↦ ?_)
  rw [kappaLogNormalMoment_zero_param]
  refine (div_le_div_of_nonneg_right (hupper_m ℓ) (Real.exp_pos _).le).trans_eq ?_
  rw [add_div, one_div, ← Real.exp_neg,
    show C ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log C) by rw [Real.exp_nat_mul, Real.exp_log hC_pos],
    ← Real.exp_add, ← Real.exp_sub]
  congr 1 <;> congr 1 <;> ring

/-- Explicit negation form of `kappaLogNormalMoment_div_logNormal_tendsto_zero` (Remark L794–796):
for `κ ≠ 0` and `σ ≠ 0`, `m_{X;ℓ}(κ; μ, σ) / m_{X;ℓ}(0; μ, σ)` does not converge to `1` as
`ℓ → ∞`. -/
theorem not_tendsto_kappaLogNormalMoment_div_logNormal_one (μ : ℝ) {σ κ : ℝ} (hσ : σ ≠ 0)
    (hκ : κ ≠ 0) :
    ¬ Tendsto (fun ℓ : ℕ ↦ kappaLogNormalMoment ℓ κ μ σ / kappaLogNormalMoment ℓ 0 μ σ)
      atTop (𝓝 1) :=
  fun h ↦ zero_ne_one
    (tendsto_nhds_unique (kappaLogNormalMoment_div_logNormal_tendsto_zero μ hσ hκ) h)

/-! ### 2. Moment Ordering for `μ ≥ 0` and Ordering Reversal for `μ < 0` (Section 3.3, L821–827) -/

private lemma integrable_kappaExp_mul_gaussianPDFReal (κ μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Integrable (fun y : ℝ ↦
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change Integrable (fun y : ℝ ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ v y)
  have h1 := integrable_kappaExp_pow_var κ μ v ℓ
  rw [gaussianReal_of_var_ne_zero μ (nnreal_coe_sq_ne_zero rfl hσ.ne'), integrable_withDensity_iff
    (measurable_gaussianPDF μ v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h1
  exact h1.congr (ae_of_all _ fun y ↦ by simp [toReal_gaussianPDF, Real.kappaExp_pow κ hℓ y,
    mul_comm])

private lemma kappaExpParamFactor_neg_of_pos {u : ℝ} (hu : 0 < u) : kappaExpParamFactor u < 0 := by
  let g : ℝ → ℝ := fun t ↦ t / √(1 + t ^ 2) - Real.arsinh t
  have hd (t : ℝ) : HasDerivAt g (-(t ^ 2) / (1 + t ^ 2) ^ ((3 : ℝ) / 2)) t := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hrpos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr hpos
    have hrad : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by simp)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (2 * t / (2 * √(1 + t ^ 2))) t :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp t hrad).congr_deriv (by ring)
    refine (((hasDerivAt_id' t).div hsqrt hrpos.ne').sub
      (by simpa using Real.hasDerivAt_arsinh t)).congr_deriv ?_
    rw [show (1 + t ^ 2) ^ ((3 : ℝ) / 2) = √(1 + t ^ 2) ^ 3 by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hpos.le,
        ← Real.sqrt_eq_rpow, Real.rpow_natCast]]
    field_simp [hrpos.ne']; nlinarith [Real.sq_sqrt hpos.le]
  have hg0 : g u < 0 := by
    simpa [g] using (strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hd t).deriv]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht))
          (Real.rpow_pos_of_pos (by positivity) _)) (Set.mem_Ici.mpr le_rfl) hu.le hu
  rw [kappaExpParamFactor_def, show Real.log (√(1 + u ^ 2) + u) = Real.arsinh u by
      rw [add_comm, ← Real.exp_arsinh, Real.log_exp],
    show -√(1 + u ^ 2) * Real.arsinh u + u = √(1 + u ^ 2) * g u by
      dsimp [g]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']; ring]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by positivity)) hg0

private lemma strictAntiOn_kappaExp_param {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (fun κ : ℝ ↦ Real.kappaExp κ y) (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_kappaExp_param y).continuousOn fun κ hκ ↦ by
    rw [interior_Ici] at hκ; have hκ0 : 0 < κ := hκ
    rw [(kappaExp_param_hasDerivAt hκ0.ne' y).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (kappaExpParamFactor_neg_of_pos (mul_pos hκ0 hy)) (Real.kappaExp_pos κ y)) (by positivity)

/-- **Valid moment ordering for `μ ≥ 0`**: for all `μ ≥ 0`, `σ > 0`, `ℓ ≠ 0`, and
`0 ≤ κ < κ'`, `m_{X;ℓ}(κ'; μ, σ) < m_{X;ℓ}(κ; μ, σ)`. -/
theorem kappaLogNormalMoment_strictAnti_kappa_of_nonneg {μ σ κ κ' : ℝ} (hμ : 0 ≤ μ) (hσ : 0 < σ)
    (hκ : 0 ≤ κ) (hκκ' : κ < κ') {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMoment ℓ κ' μ σ < kappaLogNormalMoment ℓ κ μ σ := by
  rw [kappaLogNormalMoment_scaling κ' μ σ hℓ, kappaLogNormalMoment_scaling κ μ σ hℓ]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
  set μ₁ := (ℓ : ℝ) * μ; set σ₁ := (ℓ : ℝ) * σ; set k₁ := κ / (ℓ : ℝ); set k₂ := κ' / (ℓ : ℝ)
  have hσ₁ : 0 < σ₁ := mul_pos hℓpos hσ
  have hk₁ : 0 ≤ k₁ := div_nonneg hκ hℓpos.le
  have hk₁₂ : k₁ < k₂ := div_lt_div_of_pos_right hκκ' hℓpos
  let v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  let f : ℝ → ℝ := fun y ↦ (Real.kappaExp k₁ y - Real.kappaExp k₂ y) * gaussianPDFReal μ₁ v₁ y
  have hint (k : ℝ) : Integrable (fun y ↦ Real.kappaExp k y * gaussianPDFReal μ₁ v₁ y) := by
    have hi := integrable_kappaExp_mul_gaussianPDFReal k μ₁ hσ₁ Nat.one_ne_zero
    change Integrable (fun y ↦ Real.kappaExp (k / ↑(1 : ℕ)) (↑(1 : ℕ) * y) *
      gaussianPDFReal μ₁ v₁ y) at hi; simpa using hi
  have hf_int : Integrable f :=
    ((hint k₁).sub (hint k₂)).congr (ae_of_all _ fun y ↦ by dsimp [f]; ring)
  have hdiff_eq : kappaLogNormalMoment 1 k₁ μ₁ σ₁ - kappaLogNormalMoment 1 k₂ μ₁ σ₁ =
      ∫ y in Set.Ioi (0 : ℝ), (f y + f (-y)) := by
    have ha := kappaLogNormalMoment_eq_integral_gaussianPDFReal k₁ μ₁ hσ₁ Nat.one_ne_zero
    have hb := kappaLogNormalMoment_eq_integral_gaussianPDFReal k₂ μ₁ hσ₁ Nat.one_ne_zero
    change _ = ∫ y, Real.kappaExp (k₁ / ↑(1 : ℕ)) (↑(1 : ℕ) * y) * gaussianPDFReal μ₁ v₁ y at ha
    change _ = ∫ y, Real.kappaExp (k₂ / ↑(1 : ℕ)) (↑(1 : ℕ) * y) * gaussianPDFReal μ₁ v₁ y at hb
    have hsub : kappaLogNormalMoment 1 k₁ μ₁ σ₁ - kappaLogNormalMoment 1 k₂ μ₁ σ₁ = ∫ y, f y := by
      rw [ha, hb]; simp only [Nat.cast_one, div_one, one_mul, ← integral_sub (hint k₁) (hint k₂)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [f]; ring)
    have hneg_part : ∫ y in Set.Iic (0 : ℝ), f y = ∫ y in Set.Ioi (0 : ℝ), f (-y) := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self, show (fun y : ℝ ↦ (Set.Iio (0 : ℝ)).indicator f (-y)) =
          (Set.Ioi (0 : ℝ)).indicator (fun y ↦ f (-y)) from
          funext fun y ↦ by simp [Set.indicator_apply], integral_indicator measurableSet_Ioi]
    rw [hsub, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf_int, Set.compl_Ioi,
      hneg_part, ← integral_add hf_int.integrableOn (hf_int.comp_neg).integrableOn]
  have hpos_int_fn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < f y + f (-y) := fun y (hy : 0 < y) ↦ by
    set A := Real.kappaExp k₁ y; set B := Real.kappaExp k₂ y
    have hA_pos : 0 < A := Real.kappaExp_pos k₁ y
    have hB_pos : 0 < B := Real.kappaExp_pos k₂ y
    have hAB : B < A := strictAntiOn_kappaExp_param hy hk₁ (hk₁.trans hk₁₂.le) hk₁₂
    have hB1 : 1 < B := by simpa [Real.kappaExp_zero_right] using Real.strictMono_kappaExp k₂ hy
    have hg_sum : 0 < (A - B) + (Real.kappaExp k₁ (-y) - Real.kappaExp k₂ (-y)) := by
      rw [Real.kappaExp_neg k₁ y, Real.kappaExp_neg k₂ y, show (A - B) + (A⁻¹ - B⁻¹) =
        (A - B) * (1 - (A * B)⁻¹) by
          have := hA_pos.ne'; have := hB_pos.ne'
          field_simp; ring]
      exact mul_pos (sub_pos.mpr hAB) (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith)))
    have hp_le : gaussianPDFReal μ₁ v₁ (-y) ≤ gaussianPDFReal μ₁ v₁ y := by
      simp only [gaussianPDFReal]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (by nlinarith [mul_nonneg hℓpos.le hμ]))
          (by positivity))) (by positivity)
    rw [show f y + f (-y) = (gaussianPDFReal μ₁ v₁ y - gaussianPDFReal μ₁ v₁ (-y)) * (A - B) +
        gaussianPDFReal μ₁ v₁ (-y) *
          ((A - B) + (Real.kappaExp k₁ (-y) - Real.kappaExp k₂ (-y))) by dsimp [f, A, B]; ring]
    linarith [mul_nonneg (sub_nonneg.mpr hp_le) (sub_nonneg.mpr hAB.le),
      mul_pos (gaussianPDFReal_pos μ₁ v₁ (-y) (nnreal_coe_sq_ne_zero rfl hσ₁.ne')) hg_sum]
  have hpos_int : 0 < ∫ y in Set.Ioi (0 : ℝ), (f y + f (-y)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hpos_int_fn y hy).le)
      (hf_int.integrableOn.add (hf_int.comp_neg).integrableOn)]
    exact (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩).trans_le
      (measure_mono fun y hy ↦ ⟨(hpos_int_fn y hy).ne', hy⟩)
  linarith

/-- Non-strict moment upper bound by the lognormal moment when `μ ≥ 0`. -/
theorem kappaLogNormalMoment_le_logNormal_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (κ σ : ℝ) (ℓ : ℕ) :
    kappaLogNormalMoment ℓ κ μ σ ≤ Real.exp ((ℓ : ℝ) * μ + (ℓ : ℝ) ^ 2 * σ ^ 2 / 2) := by
  rw [← kappaLogNormalMoment_zero_param ℓ μ σ, ← kappaLogNormalMoment_abs_param ℓ κ μ σ]
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · rcases eq_or_lt_of_le (abs_nonneg κ) with hk0 | hkpos
    · rw [← hk0]
    · rcases eq_or_ne σ 0 with rfl | hσ
      · let v0 : ℝ≥0 := ⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩
        have hv0 : v0 = 0 := NNReal.eq (by change (0 : ℝ) ^ 2 = 0; norm_num)
        have ha := kappaLogNormalMoment_eq_integral_kappaExp_pow ℓ |κ| μ 0
        have hb := kappaLogNormalMoment_eq_integral_kappaExp_pow ℓ 0 μ 0
        change _ = ∫ y, Real.kappaExp |κ| y ^ ℓ ∂gaussianReal μ v0 at ha
        change _ = ∫ y, Real.kappaExp 0 y ^ ℓ ∂gaussianReal μ v0 at hb
        rw [ha, hb, hv0, gaussianReal_zero_var, integral_dirac, integral_dirac]
        simpa [Real.kappaExp_zero_left] using
          pow_le_pow_left₀ (Real.kappaExp_pos |κ| μ).le (kappaExp_le_exp_of_nonneg hkpos.le hμ) ℓ
      · have hσ_eq (k : ℝ) : kappaLogNormalMoment ℓ k μ σ = kappaLogNormalMoment ℓ k μ |σ| := by
          simp only [kappaLogNormalMoment_def, sq_abs]
        rw [hσ_eq |κ|, hσ_eq 0]
        exact (kappaLogNormalMoment_strictAnti_kappa_of_nonneg hμ (abs_pos.mpr hσ)
          le_rfl hkpos hℓ).le

private lemma gaussianReal_one_Icc_real_ge (μ : ℝ) {c : ℝ} (hc : 0 < c) :
    1 - 1 / c ^ 2 ≤ (gaussianReal μ 1).real (Set.Icc (μ - c) (μ + c)) := by
  let S : Set ℝ := {y : ℝ | c ≤ |y - μ|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hint_sq : Integrable (fun y : ℝ ↦ (y - μ) ^ 2) (gaussianReal μ 1) :=
    (((integrable_sq_gaussianReal μ 1).add (integrable_const (μ ^ 2))).const_mul 2).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (y + μ)])
  have hmarkov : c ^ 2 * (gaussianReal μ 1).real S ≤ 1 := by
    have hle := integral_mono ((integrable_const (c ^ 2)).indicator hS_meas) hint_sq fun y ↦ by
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]; simpa [sq_abs] using pow_le_pow_left₀ hc.le hy 2
      · rw [Set.indicator_of_notMem hy]; exact sq_nonneg _
    rw [integral_indicator hS_meas, integral_const, smul_eq_mul, mul_comm,
      Measure.real_def, Measure.restrict_apply_univ] at hle
    have hvar : ∫ y, (y - μ) ^ 2 ∂gaussianReal μ 1 = 1 := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ 1 1
    rw [Measure.real_def]; linarith
  have hsub : (Set.Icc (μ - c) (μ + c))ᶜ ⊆ S := fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy; dsimp [S]
    rcases hy with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;>
      linarith
  have hS_le : (gaussianReal μ 1).real S ≤ 1 / c ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by linarith)
  have hcomp_real := (measureReal_mono (μ := gaussianReal μ 1) hsub).trans hS_le
  rw [measureReal_compl measurableSet_Icc, probReal_univ] at hcomp_real; linarith

private lemma kappaLogNormalMoment_var_one (ℓ : ℕ) (κ μ : ℝ) :
    kappaLogNormalMoment ℓ κ μ 1 = ∫ y, Real.kappaExp κ y ^ ℓ ∂gaussianReal μ 1 := by
  let v1 : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
  have hv1 : v1 = 1 := NNReal.eq (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have h := kappaLogNormalMoment_eq_integral_kappaExp_pow ℓ κ μ 1
  change _ = ∫ y, Real.kappaExp κ y ^ ℓ ∂gaussianReal μ v1 at h; rwa [hv1] at h

private lemma kappaLogNormalMoment_one_one_lower (μ : ℝ) :
    (3 / 4 : ℝ) * Real.kappaExp 1 (μ - 2) ≤ kappaLogNormalMoment 1 1 μ 1 := by
  rw [kappaLogNormalMoment_var_one]; simp only [pow_one]
  let I : Set ℝ := Set.Icc (μ - 2) (μ + 2)
  have hint : Integrable (fun y : ℝ ↦ Real.kappaExp 1 y) (gaussianReal μ 1) := by
    simpa only [pow_one] using integrable_kappaExp_pow_var 1 μ 1 1
  have hlow := setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn
    measurableSet_Icc fun y (hy : y ∈ I) ↦ (Real.strictMono_kappaExp 1).monotone hy.1
  rw [setIntegral_const, smul_eq_mul] at hlow
  have h34 : (3 / 4 : ℝ) ≤ (gaussianReal μ 1).real I := by
    linarith [gaussianReal_one_Icc_real_ge μ (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_right h34 (Real.kappaExp_pos 1 _).le).trans
    (hlow.trans (setIntegral_le_integral (s := I) hint
      (ae_of_all _ fun y ↦ (Real.kappaExp_pos 1 y).le)))

private lemma inv_lt_kappaExp_one_neg {a M : ℝ} (ha : 0 ≤ a) (hM : √(1 + a ^ 2) + a < M) :
    1 / M < Real.kappaExp 1 (-a) := by
  rw [Real.kappaExp_neg, Real.kappaExp_of_ne_zero one_ne_zero, div_one, Real.rpow_one,
    one_pow, one_mul, one_mul, one_div]
  exact inv_strictAnti₀ (by positivity) hM

/-- Boundary reversal witness confirming Section 3.3 (L825–826): when `f_Y` is non-negligible on
`y < 0` at `(μ, σ, ℓ) = (-5, 1, 1)`, `m_{X;1}(0; -5, 1) < m_{X;1}(1; -5, 1)`. -/
theorem moment_ordering_reversal_zero_vs_one :
    kappaLogNormalMoment 1 0 (-5) 1 < kappaLogNormalMoment 1 1 (-5) 1 := by
  have h0 : kappaLogNormalMoment 1 0 (-5) 1 < 1 / 20 := by
    rw [kappaLogNormalMoment_zero_param, show ((1 : ℕ) : ℝ) * (-5 : ℝ) +
      ((1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 2 = -(9 / 2) by norm_num, Real.exp_neg]
    have hp := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)] :
      (3 / 2 : ℝ) < Real.exp (1 / 2)) (by norm_num) (by decide : 9 ≠ 0)
    rw [← Real.exp_nat_mul, show ((9 : ℕ) : ℝ) * (1 / 2) = 9 / 2 by norm_num] at hp
    linarith [inv_strictAnti₀ (by positivity) hp, show ((3 / 2 : ℝ) ^ 9)⁻¹ < 1 / 20 by norm_num]
  have h8 : √(1 + (7 : ℝ) ^ 2) < 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hk := inv_lt_kappaExp_one_neg (by norm_num) (by linarith : √(1 + (7 : ℝ) ^ 2) + 7 < 15)
  have hlow := kappaLogNormalMoment_one_one_lower (-5)
  rw [show (-5 - 2 : ℝ) = -7 by norm_num] at hlow; linarith

/-- Boundary reversal witness confirming Section 3.3 (L825–826) with both `κ, κ' > 0`: at
`(μ, σ, ℓ) = (-50, 1, 1)`, `m_{X;1}(1 / 2; -50, 1) < m_{X;1}(1; -50, 1)`. -/
theorem moment_ordering_reversal_pos :
    kappaLogNormalMoment 1 (1 / 2) (-50) 1 < kappaLogNormalMoment 1 1 (-50) 1 := by
  have h53 : √(1 + (52 : ℝ) ^ 2) < 53 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hk := inv_lt_kappaExp_one_neg (by norm_num) (by linarith : √(1 + (52 : ℝ) ^ 2) + 52 < 105)
  have hlow := kappaLogNormalMoment_one_one_lower (-50)
  rw [show (-50 - 2 : ℝ) = -52 by norm_num] at hlow
  have hhalf : kappaLogNormalMoment 1 (1 / 2) (-50) 1 ≤ 3 / 625 := by
    rw [kappaLogNormalMoment_var_one]; simp only [pow_one]
    let g : ℝ → ℝ := fun y ↦
      (1 / 625 : ℝ) + (Set.Ioi (-25 : ℝ)).indicator (fun _ ↦ 1) y + Real.exp y
    have hk25 : Real.kappaExp (1 / 2) (-25) ≤ 1 / 625 := by
      rw [Real.kappaExp_neg, Real.kappaExp_of_ne_zero (by norm_num),
        show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hge : 25 < √(1 + (1 / 2 : ℝ) ^ 2 * 25 ^ 2) + (1 / 2 : ℝ) * 25 := by
        linarith [Real.lt_sqrt_of_sq_lt
          (by norm_num : (25 / 2 : ℝ) ^ 2 < 1 + (1 / 2 : ℝ) ^ 2 * 25 ^ 2)]
      have hsq2 : 625 < (√(1 + (1 / 2 : ℝ) ^ 2 * 25 ^ 2) + (1 / 2 : ℝ) * 25) ^ 2 := by
        nlinarith [pow_lt_pow_left₀ hge (by norm_num) two_ne_zero]
      exact (inv_strictAnti₀ (by norm_num) hsq2).le.trans_eq (by norm_num)
    have hpt (y : ℝ) : Real.kappaExp (1 / 2) y ≤ g y := by
      dsimp [g]; rcases le_or_gt y (-25) with hy | hy
      · linarith [(Real.strictMono_kappaExp (1 / 2)).monotone hy, Set.indicator_nonneg
          (fun (_ : ℝ) _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) y (s := Set.Ioi (-25 : ℝ)), Real.exp_pos y]
      · rw [Set.indicator_of_mem hy]; rcases le_or_gt y 0 with hy0 | hy0
        · linarith [show Real.kappaExp (1 / 2) y ≤ 1 by
            simpa [Real.kappaExp_zero_right] using (Real.strictMono_kappaExp (1 / 2)).monotone hy0,
            Real.exp_pos y]
        · linarith [kappaExp_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hy0.le]
    have hint_k : Integrable (fun y : ℝ ↦ Real.kappaExp (1 / 2) y) (gaussianReal (-50) 1) := by
      simpa only [pow_one] using integrable_kappaExp_pow_var (1 / 2) (-50) 1 1
    have hint_ind : Integrable ((Set.Ioi (-25 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        (gaussianReal (-50) 1) := (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have hint_exp : Integrable Real.exp (gaussianReal (-50) 1) := by
      simpa using integrable_exp_mul_gaussianReal (μ := (-50 : ℝ)) (v := 1) 1
    have hmono : ∫ y, Real.kappaExp (1 / 2) y ∂gaussianReal (-50) 1 ≤
        ∫ y, g y ∂gaussianReal (-50) 1 :=
      integral_mono hint_k (((integrable_const (1 / 625 : ℝ)).add hint_ind).add hint_exp) hpt
    have hcc := gaussianReal_one_Icc_real_ge (-50) (by norm_num : (0 : ℝ) < 25)
    norm_num at hcc
    have hle := measureReal_mono (show Set.Ioi (-25 : ℝ) ⊆ (Set.Icc (-75 : ℝ) (-25))ᶜ from
      fun y hy ↦ by
        simp only [Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy ⊢
        right; linarith) (μ := gaussianReal (-50) 1)
    rw [measureReal_compl measurableSet_Icc, probReal_univ] at hle
    have htail : (gaussianReal (-50) 1).real (Set.Ioi (-25 : ℝ)) ≤ 1 / 625 := by linarith
    have hexp_int : ∫ y, Real.exp y ∂gaussianReal (-50) 1 ≤ 1 / 625 := by
      have hmgf := congrFun (mgf_id_gaussianReal (μ := (-50 : ℝ)) (v := 1)) 1
      simp only [mgf, id_eq, mul_one, one_mul, NNReal.coe_one] at hmgf
      rw [hmgf, show (-50 : ℝ) + (1 : ℝ) ^ 2 / 2 = -(99 / 2) by norm_num, Real.exp_neg]
      have hp := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp one_ne_zero] :
        (2 : ℝ) < Real.exp 1) (by norm_num) (by decide : 10 ≠ 0)
      rw [← Real.exp_nat_mul, mul_one] at hp
      linarith [inv_strictAnti₀ (by positivity) (hp.trans (Real.exp_lt_exp.mpr
        (by norm_num : (10 : ℝ) < 99 / 2))), show ((2 : ℝ) ^ 10)⁻¹ < 1 / 625 by norm_num]
    have hg_eval : ∫ y, g y ∂gaussianReal (-50) 1 =
        1 / 625 + (gaussianReal (-50) 1).real (Set.Ioi (-25 : ℝ)) +
          ∫ y, Real.exp y ∂gaussianReal (-50) 1 := by
      have hg1 : (fun y : ℝ ↦ g y) = fun y : ℝ ↦ (1 / 625 : ℝ) +
          (Set.Ioi (-25 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) y + Real.exp y := rfl
      rw [hg1, integral_add ((integrable_const (1 / 625 : ℝ)).fun_add hint_ind) hint_exp,
        integral_add (integrable_const (1 / 625 : ℝ)) hint_ind, integral_const,
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, smul_eq_mul,
        probReal_univ, one_mul, mul_one, Measure.real_def]
    linarith
  linarith

/-- Boundary confirmation of Section 3.3 (L825–826): moment anti-monotonicity in `κ ≥ 0` does not
extend unconditionally across `μ < 0` without the negligible-negative-tail assumption. -/
theorem not_forall_kappaLogNormalMoment_antitone_kappa :
    ¬ (∀ μ σ κ κ' : ℝ, 0 < σ → 0 ≤ κ → κ < κ' →
        kappaLogNormalMoment 1 κ' μ σ ≤ kappaLogNormalMoment 1 κ μ σ) := fun h ↦ by
  linarith [h (-5) 1 0 1 one_pos le_rfl one_pos, moment_ordering_reversal_zero_vs_one]

/-! ### 3. Pointwise Deformed-Exponential Bounds and Half-Line Integrals (Appendix C) -/

/-- Pointwise bounds on `Real.kappaExp (κ / ℓ) (ℓ * y)` for `y ≥ 0` (Eq. 70a). -/
theorem kappaExp_bounds_of_nonneg {κ : ℝ} (hκ : 0 < κ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {y : ℝ}
    (hy : 0 ≤ y) :
    (2 * κ * y) ^ ((ℓ : ℝ) / κ) ≤ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∧
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ≤
        (2 : ℝ) ^ ((ℓ : ℝ) / κ) * (1 + κ ^ 2 * y ^ 2) ^ ((ℓ : ℝ) / (2 * κ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
  rw [← Real.kappaExp_pow κ hℓ y, ← Real.rpow_natCast (Real.kappaExp κ y) ℓ]
  refine ⟨?_, ?_⟩
  · rw [Real.kappaExp_of_ne_zero hκ.ne']
    have hsq : κ * y ≤ √(1 + κ ^ 2 * y ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [show (κ * y) ^ 2 = κ ^ 2 * y ^ 2 by ring])
    rw [← Real.rpow_mul (by positivity : 0 ≤ √(1 + κ ^ 2 * y ^ 2) + κ * y),
      show (1 / κ) * (ℓ : ℝ) = (ℓ : ℝ) / κ by ring]
    exact Real.rpow_le_rpow (by positivity) (by linarith [mul_nonneg hκ.le hy]) (by positivity)
  · refine (Real.rpow_le_rpow (Real.kappaExp_pos κ y).le (Real.kappaExp_le_two_rpow hκ y)
      hℓpos.le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by positivity)]
    congr 2 <;> ring

/-- Pointwise bounds on `Real.kappaExp (κ / ℓ) (ℓ * y)` for `y ≤ 0` (Eq. 70b). -/
theorem kappaExp_bounds_of_nonpos {κ : ℝ} (hκ : 0 ≤ κ) (ℓ : ℕ) {y : ℝ} (hy : y ≤ 0) :
    Real.exp ((ℓ : ℝ) * y) ≤ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∧
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ≤ 1 := by
  have hℓy : (ℓ : ℝ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ℓ) hy
  refine ⟨exp_le_kappaExp_of_nonpos (div_nonneg hκ (Nat.cast_nonneg ℓ)) hℓy, ?_⟩
  simpa [Real.kappaExp_zero_right] using (Real.strictMono_kappaExp (κ / ℓ)).monotone hℓy

private lemma integral_Iic_gaussianPDFReal_exp_ell (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ) :
    ∫ y in Set.Iic (0 : ℝ),
        gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y * Real.exp ((ℓ : ℝ) * y) =
      (Real.exp ((ℓ : ℝ) * μ + (ℓ : ℝ) ^ 2 * σ ^ 2 / 2) / 2) *
        (1 - TauCeti.Real.erf ((μ + (ℓ : ℝ) * σ ^ 2) / (√2 * σ))) := by
  rw [Real.integral_Iic_gaussianPDFReal_exp_mul μ hσ (ℓ : ℝ), TauCeti.Real.erfc_def]; ring

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t) : IntegrableOn (fun y ↦ ∑ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    ∫ y in t, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in t, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrableOn_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 4. Moment Bounds Theorem 3 (Eqs. 29a–c) and Bound Scaling (Eqs. 30a–b) -/

/-- Lower bound `LB_{X;ℓ}(κ; μ, σ)` on the order-`ℓ` κ-lognormal moment (Eq. 29b). -/
def kappaLogNormalMomentLB (ℓ : ℕ) (κ μ σ : ℝ) : ℝ :=
  ((2 * κ) ^ ((ℓ : ℝ) / κ) * (2 : ℝ) ^ (((ℓ : ℝ) - κ) / (2 * κ)) * σ ^ ((ℓ : ℝ) / κ) /
      √(2 * Real.pi)) *
    Real.exp (-μ ^ 2 / (2 * σ ^ 2)) *
    (Real.Gamma (((ℓ : ℝ) + κ) / (2 * κ)) *
        Real.kummerM (((ℓ : ℝ) + κ) / (2 * κ)) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
      Real.Gamma (((ℓ : ℝ) + 2 * κ) / (2 * κ)) * (μ * √2 / σ) *
        Real.kummerM (((ℓ : ℝ) + 2 * κ) / (2 * κ)) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) +
    (Real.exp ((ℓ : ℝ) * μ + (ℓ : ℝ) ^ 2 * σ ^ 2 / 2) / 2) *
      (1 - TauCeti.Real.erf ((μ + (ℓ : ℝ) * σ ^ 2) / (√2 * σ)))

/-- Definitional unfolding of `kappaLogNormalMomentLB`. -/
theorem kappaLogNormalMomentLB_def (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMomentLB ℓ κ μ σ =
      ((2 * κ) ^ ((ℓ : ℝ) / κ) * (2 : ℝ) ^ (((ℓ : ℝ) - κ) / (2 * κ)) *
          σ ^ ((ℓ : ℝ) / κ) / √(2 * Real.pi)) *
        Real.exp (-μ ^ 2 / (2 * σ ^ 2)) *
        (Real.Gamma (((ℓ : ℝ) + κ) / (2 * κ)) *
            Real.kummerM (((ℓ : ℝ) + κ) / (2 * κ)) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
          Real.Gamma (((ℓ : ℝ) + 2 * κ) / (2 * κ)) * (μ * √2 / σ) *
            Real.kummerM (((ℓ : ℝ) + 2 * κ) / (2 * κ)) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) +
        (Real.exp ((ℓ : ℝ) * μ + (ℓ : ℝ) ^ 2 * σ ^ 2 / 2) / 2) *
          (1 - TauCeti.Real.erf ((μ + (ℓ : ℝ) * σ ^ 2) / (√2 * σ))) := by rfl

/-- Binomial summation order `n_* = ⌈ℓ / (2 * κ)⌉₊` for the upper moment bound (Theorem 3). -/
def kappaLogNormalUpperOrder (ℓ : ℕ) (κ : ℝ) : ℕ := Nat.ceil ((ℓ : ℝ) / (2 * κ))

/-- Definitional unfolding of `kappaLogNormalUpperOrder`. -/
theorem kappaLogNormalUpperOrder_def (ℓ : ℕ) (κ : ℝ) :
    kappaLogNormalUpperOrder ℓ κ = Nat.ceil ((ℓ : ℝ) / (2 * κ)) := by rfl

/-- Upper bound `UB_{X;ℓ}(κ; μ, σ)` on the order-`ℓ` κ-lognormal moment (Eq. 29c). -/
def kappaLogNormalMomentUB (ℓ : ℕ) (κ μ σ : ℝ) : ℝ :=
  (1 / 2) * (1 - TauCeti.Real.erf (μ / (√2 * σ))) +
    ((2 : ℝ) ^ ((ℓ : ℝ) / κ - 1) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) / √Real.pi) *
      ∑ m ∈ Finset.range (kappaLogNormalUpperOrder ℓ κ + 1),
        ((kappaLogNormalUpperOrder ℓ κ).choose m : ℝ) * (2 * κ ^ 2 * σ ^ 2) ^ m *
          (Real.Gamma ((m : ℝ) + 1 / 2) *
              Real.kummerM ((m : ℝ) + 1 / 2) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
            Real.Gamma ((m : ℝ) + 1) * (μ * √2 / σ) *
              Real.kummerM ((m : ℝ) + 1) (3 / 2) (μ ^ 2 / (2 * σ ^ 2)))

/-- Definitional unfolding of `kappaLogNormalMomentUB`. -/
theorem kappaLogNormalMomentUB_def (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMomentUB ℓ κ μ σ =
      (1 / 2) * (1 - TauCeti.Real.erf (μ / (√2 * σ))) +
        ((2 : ℝ) ^ ((ℓ : ℝ) / κ - 1) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) / √Real.pi) *
          ∑ m ∈ Finset.range (kappaLogNormalUpperOrder ℓ κ + 1),
            ((kappaLogNormalUpperOrder ℓ κ).choose m : ℝ) * (2 * κ ^ 2 * σ ^ 2) ^ m *
              (Real.Gamma ((m : ℝ) + 1 / 2) *
                  Real.kummerM ((m : ℝ) + 1 / 2) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
                Real.Gamma ((m : ℝ) + 1) * (μ * √2 / σ) *
                  Real.kummerM ((m : ℝ) + 1) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) := by rfl

/-- Factorial-fraction form of `kappaLogNormalMomentUB` matching Eq. (29c) literally. -/
theorem kappaLogNormalMomentUB_eq_factorial (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMomentUB ℓ κ μ σ =
      (1 / 2) * (1 - TauCeti.Real.erf (μ / (√2 * σ))) +
        ((2 : ℝ) ^ ((ℓ : ℝ) / κ - 1) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) / √Real.pi) *
          ∑ m ∈ Finset.range (kappaLogNormalUpperOrder ℓ κ + 1),
            (((kappaLogNormalUpperOrder ℓ κ)! : ℝ) /
                ((m ! : ℝ) * ((kappaLogNormalUpperOrder ℓ κ - m)! : ℝ))) *
              (2 * κ ^ 2 * σ ^ 2) ^ m *
              (Real.Gamma ((m : ℝ) + 1 / 2) *
                  Real.kummerM ((m : ℝ) + 1 / 2) (1 / 2) (μ ^ 2 / (2 * σ ^ 2)) +
                Real.Gamma ((m : ℝ) + 1) * (μ * √2 / σ) *
                  Real.kummerM ((m : ℝ) + 1) (3 / 2) (μ ^ 2 / (2 * σ ^ 2))) := by
  rw [kappaLogNormalMomentUB_def]; congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ kappaLogNormalUpperOrder ℓ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmul : ((kappaLogNormalUpperOrder ℓ κ).choose m : ℝ) *
      ((m ! : ℝ) * ((kappaLogNormalUpperOrder ℓ κ - m)! : ℝ)) =
      ((kappaLogNormalUpperOrder ℓ κ)! : ℝ) := by
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hm_le :
      (kappaLogNormalUpperOrder ℓ κ).choose m * (m ! * (kappaLogNormalUpperOrder ℓ κ - m)!) =
        (kappaLogNormalUpperOrder ℓ κ)!)
  rw [(eq_div_iff (by positivity : (m ! : ℝ) * ((kappaLogNormalUpperOrder ℓ κ - m)! : ℝ) ≠ 0)).mpr
    hmul]

private lemma kappaLogNormalMoment_split_Ioi_Iic (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMoment ℓ κ μ σ =
      (∫ y in Set.Ioi (0 : ℝ), Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) *
          gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y) +
        ∫ y in Set.Iic (0 : ℝ), Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) *
          gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : ℝ → ℝ := fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ v y
  have hm := kappaLogNormalMoment_eq_integral_gaussianPDFReal κ μ hσ hℓ
  have hf := integrable_kappaExp_mul_gaussianPDFReal κ μ hσ hℓ
  change _ = ∫ y, f y at hm; change Integrable f at hf
  rw [hm, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf, Set.compl_Ioi]

/-- **Lower moment bound** (Theorem 3, Eq. 29b): for all `μ : ℝ`, `σ > 0`, `κ > 0`, and `ℓ ≠ 0`,
`LB_{X;ℓ}(κ; μ, σ) ≤ m_{X;ℓ}(κ; μ, σ)`. -/
theorem kappaLogNormalMomentLB_le_kappaLogNormalMoment (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMomentLB ℓ κ μ σ ≤ kappaLogNormalMoment ℓ κ μ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : ℝ → ℝ := fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ v y
  have hf_int : Integrable f := integrable_kappaExp_mul_gaussianPDFReal κ μ hσ hℓ
  have hmom := kappaLogNormalMoment_split_Ioi_Iic μ hσ κ hℓ
  change _ = (∫ y in Set.Ioi (0 : ℝ), f y) + ∫ y in Set.Iic (0 : ℝ), f y at hmom
  have hr : 0 < (ℓ : ℝ) / κ := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)) hκ
  have hpos_int :
      (2 * κ) ^ ((ℓ : ℝ) / κ) *
          ∫ y in Set.Ioi (0 : ℝ), gaussianPDFReal μ v y * y ^ ((ℓ : ℝ) / κ) ≤
        ∫ y in Set.Ioi (0 : ℝ), f y := by
    rw [← integral_const_mul]
    have hi0 := (Real.integrableOn_Ioi_gaussianPDFReal_rpow μ hσ hr.le).const_mul
      ((2 * κ) ^ ((ℓ : ℝ) / κ))
    change IntegrableOn (fun y ↦ (2 * κ) ^ ((ℓ : ℝ) / κ) *
      (gaussianPDFReal μ v y * y ^ ((ℓ : ℝ) / κ))) (Set.Ioi 0) at hi0
    refine setIntegral_mono_on hi0 hf_int.integrableOn measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hlow := (kappaExp_bounds_of_nonneg hκ hℓ hy.le).1
    rw [Real.mul_rpow (by positivity) hy.le] at hlow
    rw [show (2 * κ) ^ ((ℓ : ℝ) / κ) * (gaussianPDFReal μ v y * y ^ ((ℓ : ℝ) / κ)) =
      ((2 * κ) ^ ((ℓ : ℝ) / κ) * y ^ ((ℓ : ℝ) / κ)) * gaussianPDFReal μ v y by ring]
    exact mul_le_mul_of_nonneg_right hlow (gaussianPDFReal_nonneg μ v y)
  have hneg_int :
      ∫ y in Set.Iic (0 : ℝ), gaussianPDFReal μ v y * Real.exp ((ℓ : ℝ) * y) ≤
        ∫ y in Set.Iic (0 : ℝ), f y := by
    have hi1 := Real.integrableOn_Iic_gaussianPDFReal_exp_mul μ hσ (ℓ : ℝ)
    change IntegrableOn (fun y ↦ gaussianPDFReal μ v y * Real.exp ((ℓ : ℝ) * y)) (Set.Iic 0) at hi1
    refine setIntegral_mono_on hi1 hf_int.integrableOn measurableSet_Iic fun y (hy : y ≤ 0) ↦ ?_
    rw [mul_comm (gaussianPDFReal μ v y)]
    exact mul_le_mul_of_nonneg_right (kappaExp_bounds_of_nonpos hκ.le ℓ hy).1
      (gaussianPDFReal_nonneg μ v y)
  have hpos_eval := Real.integral_Ioi_gaussianPDFReal_rpow μ hσ hr
  change ∫ y in Set.Ioi (0 : ℝ), gaussianPDFReal μ v y * y ^ ((ℓ : ℝ) / κ) = _ at hpos_eval
  have hneg_eval := integral_Iic_gaussianPDFReal_exp_ell μ hσ ℓ
  change ∫ y in Set.Iic (0 : ℝ), gaussianPDFReal μ v y * Real.exp ((ℓ : ℝ) * y) = _ at hneg_eval
  rw [kappaLogNormalMomentLB_def, hmom]
  refine le_trans (le_of_eq ?_) (add_le_add hpos_int hneg_int)
  rw [hpos_eval, hneg_eval,
    show ((ℓ : ℝ) / κ + 1) / 2 = ((ℓ : ℝ) + κ) / (2 * κ) by field_simp [hκ.ne'],
    show ((ℓ : ℝ) / κ + 2) / 2 = ((ℓ : ℝ) + 2 * κ) / (2 * κ) by field_simp [hκ.ne'],
    show ((ℓ : ℝ) / κ - 1) / 2 = ((ℓ : ℝ) - κ) / (2 * κ) by field_simp [hκ.ne']]
  congr 1
  rw [← mul_assoc ((2 * κ) ^ ((ℓ : ℝ) / κ)), ← mul_assoc ((2 * κ) ^ ((ℓ : ℝ) / κ))]
  congr 2; ring

/-- **Upper moment bound** (Theorem 3, Eq. 29c): for all `μ : ℝ`, `σ > 0`, `κ > 0`, and `ℓ ≠ 0`,
`m_{X;ℓ}(κ; μ, σ) ≤ UB_{X;ℓ}(κ; μ, σ)`. -/
theorem kappaLogNormalMoment_le_kappaLogNormalMomentUB (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMoment ℓ κ μ σ ≤ kappaLogNormalMomentUB ℓ κ μ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : ℝ → ℝ := fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) * gaussianPDFReal μ v y
  have hf_int : Integrable f := integrable_kappaExp_mul_gaussianPDFReal κ μ hσ hℓ
  have hmom := kappaLogNormalMoment_split_Ioi_Iic μ hσ κ hℓ
  change _ = (∫ y in Set.Ioi (0 : ℝ), f y) + ∫ y in Set.Iic (0 : ℝ), f y at hmom
  set nStar : ℕ := kappaLogNormalUpperOrder ℓ κ
  let term : ℕ → ℝ → ℝ := fun m y ↦
    (nStar.choose m : ℝ) * κ ^ (2 * m) * (gaussianPDFReal μ v y * y ^ (2 * m))
  have hterm_int : ∀ m ∈ Finset.range (nStar + 1), IntegrableOn (term m) (Set.Ioi 0) := fun m _ ↦ by
    have hi := Real.integrableOn_Ioi_gaussianPDFReal_rpow μ hσ (Nat.cast_nonneg (2 * m))
    change IntegrableOn (fun y : ℝ ↦ gaussianPDFReal μ v y * y ^ ((2 * m : ℕ) : ℝ))
      (Set.Ioi 0) at hi
    exact (hi.congr_fun (fun y _ ↦ by rw [Real.rpow_natCast]) measurableSet_Ioi).const_mul _
  have hsum_int := integrableOn_finset_sum' (Finset.range (nStar + 1)) hterm_int
  have hpos_int :
      ∫ y in Set.Ioi (0 : ℝ), f y ≤
        (2 : ℝ) ^ ((ℓ : ℝ) / κ) *
          ∫ y in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range (nStar + 1), term m y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf_int.integrableOn (hsum_int.const_mul _) measurableSet_Ioi
      fun y (hy : 0 < y) ↦ ?_
    have hrpow_le : (1 + κ ^ 2 * y ^ 2) ^ ((ℓ : ℝ) / (2 * κ)) ≤
        (1 + κ ^ 2 * y ^ 2) ^ nStar := by
      rw [← Real.rpow_natCast (1 + κ ^ 2 * y ^ 2) nStar]
      exact Real.rpow_le_rpow_of_exponent_le
        (by linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg y)]) (Nat.le_ceil _)
    have hbin : (1 + κ ^ 2 * y ^ 2) ^ nStar =
        ∑ m ∈ Finset.range (nStar + 1), (nStar.choose m : ℝ) * κ ^ (2 * m) * y ^ (2 * m) := by
      rw [add_comm (1 : ℝ), add_pow]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    have hsum_eq : ∑ m ∈ Finset.range (nStar + 1), term m y =
        gaussianPDFReal μ v y * (1 + κ ^ 2 * y ^ 2) ^ nStar := by
      rw [hbin, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [term]; ring
    rw [hsum_eq]
    have hpdf : 0 ≤ gaussianPDFReal μ v y := gaussianPDFReal_nonneg μ v y
    exact (mul_le_mul_of_nonneg_right ((kappaExp_bounds_of_nonneg hκ hℓ hy.le).2.trans
      (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg two_pos.le _))) hpdf).trans_eq
      (by ring)
  have hneg_int : ∫ y in Set.Iic (0 : ℝ), f y ≤
      (1 / 2) * (1 - TauCeti.Real.erf (μ / (√2 * σ))) := by
    have hiic : ∫ y in Set.Iic (0 : ℝ), gaussianPDFReal μ v y =
        (1 / 2) * (1 - TauCeti.Real.erf (μ / (√2 * σ))) := by
      simpa [TauCeti.Real.erfc_def] using Real.integral_Iic_gaussianPDFReal_exp_mul μ hσ 0
    rw [← hiic]
    refine setIntegral_mono_on hf_int.integrableOn
      (integrable_gaussianPDFReal μ v).integrableOn measurableSet_Iic fun y (hy : y ≤ 0) ↦ ?_
    simpa [one_mul] using mul_le_mul_of_nonneg_right (kappaExp_bounds_of_nonpos hκ.le ℓ hy).2
      (gaussianPDFReal_nonneg μ v y)
  rw [kappaLogNormalMomentUB_def, hmom, add_comm]
  refine add_le_add hneg_int (hpos_int.trans_eq ?_)
  rw [setIntegral_finset_sum' _ hterm_int, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [term]; rw [integral_const_mul]
  have heval := Real.integral_Ioi_gaussianPDFReal_pow_two_mul μ hσ m
  change ∫ y in Set.Ioi (0 : ℝ), gaussianPDFReal μ v y * y ^ (2 * m) = _ at heval
  have h2 : (2 : ℝ) ^ ((ℓ : ℝ) / κ) * (2 : ℝ) ^ ((m : ℝ) - 1) =
      (2 : ℝ) ^ ((ℓ : ℝ) / κ - 1) * (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [heval, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  simp only [← mul_assoc]
  congr 1
  calc (2 : ℝ) ^ ((ℓ : ℝ) / κ) * (nStar.choose m : ℝ) * κ ^ (2 * m) *
        (2 ^ ((m : ℝ) - 1) * σ ^ (2 * m) / √Real.pi) * Real.exp (-μ ^ 2 / (2 * σ ^ 2))
      = ((2 : ℝ) ^ ((ℓ : ℝ) / κ) * (2 : ℝ) ^ ((m : ℝ) - 1)) *
          ((nStar.choose m : ℝ) * κ ^ (2 * m) * σ ^ (2 * m) *
            Real.exp (-μ ^ 2 / (2 * σ ^ 2)) / √Real.pi) := by ring
    _ = ((2 : ℝ) ^ ((ℓ : ℝ) / κ - 1) * (2 : ℝ) ^ m) *
          ((nStar.choose m : ℝ) * κ ^ (2 * m) * σ ^ (2 * m) *
            Real.exp (-μ ^ 2 / (2 * σ ^ 2)) / √Real.pi) := by rw [h2]
    _ = _ := by ring

/-- **Moment bounds theorem** (Theorem 3, Eq. 29a): for all `μ : ℝ`, `σ > 0`, `κ > 0`, and
`ℓ ≠ 0`, `LB_{X;ℓ}(κ; μ, σ) ≤ m_{X;ℓ}(κ; μ, σ) ≤ UB_{X;ℓ}(κ; μ, σ)`. -/
theorem kappaLogNormalMoment_bounds (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMomentLB ℓ κ μ σ ≤ kappaLogNormalMoment ℓ κ μ σ ∧
      kappaLogNormalMoment ℓ κ μ σ ≤ kappaLogNormalMomentUB ℓ κ μ σ :=
  ⟨kappaLogNormalMomentLB_le_kappaLogNormalMoment μ hσ hκ hℓ,
   kappaLogNormalMoment_le_kappaLogNormalMomentUB μ hσ hκ hℓ⟩

/-- Scaling invariance of the upper moment bound (Remark, Eq. 30a):
`UB_{X;ℓ}(κ; μ, σ) = UB_{X;1}(κ / ℓ; ℓ μ, ℓ σ)`. -/
theorem kappaLogNormalMomentUB_scaling (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMomentUB ℓ κ μ σ =
      kappaLogNormalMomentUB 1 (κ / ℓ) ((ℓ : ℝ) * μ) ((ℓ : ℝ) * σ) := by
  have hℓne : (ℓ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)).ne'
  rw [kappaLogNormalMomentUB_def, kappaLogNormalMomentUB_def,
    show kappaLogNormalUpperOrder 1 (κ / ℓ) = kappaLogNormalUpperOrder ℓ κ by
      simp only [kappaLogNormalUpperOrder_def, Nat.cast_one]; congr 1; field_simp [hℓne],
    show ((ℓ : ℝ) * μ) / (√2 * ((ℓ : ℝ) * σ)) = μ / (√2 * σ) by field_simp [hℓne, hσ.ne'],
    show ((1 : ℕ) : ℝ) / (κ / (ℓ : ℝ)) - 1 = (ℓ : ℝ) / κ - 1 by
      simp only [Nat.cast_one]; field_simp [hℓne, hκ.ne'],
    show -((ℓ : ℝ) * μ) ^ 2 / (2 * ((ℓ : ℝ) * σ) ^ 2) = -μ ^ 2 / (2 * σ ^ 2) by
      field_simp [hℓne, hσ.ne'],
    show 2 * (κ / (ℓ : ℝ)) ^ 2 * ((ℓ : ℝ) * σ) ^ 2 = 2 * κ ^ 2 * σ ^ 2 by field_simp [hℓne],
    show (ℓ : ℝ) * μ * √2 / ((ℓ : ℝ) * σ) = μ * √2 / σ by field_simp [hℓne, hσ.ne'],
    show ((ℓ : ℝ) * μ) ^ 2 / (2 * ((ℓ : ℝ) * σ) ^ 2) = μ ^ 2 / (2 * σ ^ 2) by
      field_simp [hℓne, hσ.ne']]

/-- Scaling invariance of the lower moment bound (Remark, Eq. 30b):
`LB_{X;ℓ}(κ; μ, σ) = LB_{X;1}(κ / ℓ; ℓ μ, ℓ σ)`. -/
theorem kappaLogNormalMomentLB_scaling (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    kappaLogNormalMomentLB ℓ κ μ σ =
      kappaLogNormalMomentLB 1 (κ / ℓ) ((ℓ : ℝ) * μ) ((ℓ : ℝ) * σ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
  have hℓne : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
  rw [kappaLogNormalMomentLB_def, kappaLogNormalMomentLB_def]
  have hpow_pref :
      (2 * (κ / (ℓ : ℝ))) ^ ((ℓ : ℝ) / κ) * ((ℓ : ℝ) * σ) ^ ((ℓ : ℝ) / κ) =
        (2 * κ) ^ ((ℓ : ℝ) / κ) * σ ^ ((ℓ : ℝ) / κ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) hσ.le]
    congr 1; field_simp [hℓne]
  rw [show ((1 : ℕ) : ℝ) / (κ / (ℓ : ℝ)) = (ℓ : ℝ) / κ by
      simp only [Nat.cast_one]; field_simp [hℓne, hκ.ne'],
    show (((1 : ℕ) : ℝ) - κ / (ℓ : ℝ)) / (2 * (κ / (ℓ : ℝ))) = ((ℓ : ℝ) - κ) / (2 * κ) by
      simp only [Nat.cast_one]; field_simp [hℓne, hκ.ne'],
    show (((1 : ℕ) : ℝ) + κ / (ℓ : ℝ)) / (2 * (κ / (ℓ : ℝ))) = ((ℓ : ℝ) + κ) / (2 * κ) by
      simp only [Nat.cast_one]; field_simp [hℓne, hκ.ne'],
    show (((1 : ℕ) : ℝ) + 2 * (κ / (ℓ : ℝ))) / (2 * (κ / (ℓ : ℝ))) =
        ((ℓ : ℝ) + 2 * κ) / (2 * κ) by
      simp only [Nat.cast_one]; field_simp [hℓne, hκ.ne'],
    show -((ℓ : ℝ) * μ) ^ 2 / (2 * ((ℓ : ℝ) * σ) ^ 2) = -μ ^ 2 / (2 * σ ^ 2) by
      field_simp [hℓne, hσ.ne'],
    show ((ℓ : ℝ) * μ) ^ 2 / (2 * ((ℓ : ℝ) * σ) ^ 2) = μ ^ 2 / (2 * σ ^ 2) by
      field_simp [hℓne, hσ.ne'],
    show (ℓ : ℝ) * μ * √2 / ((ℓ : ℝ) * σ) = μ * √2 / σ by field_simp [hℓne, hσ.ne'],
    show ((1 : ℕ) : ℝ) * ((ℓ : ℝ) * μ) + ((1 : ℕ) : ℝ) ^ 2 * ((ℓ : ℝ) * σ) ^ 2 / 2 =
        (ℓ : ℝ) * μ + (ℓ : ℝ) ^ 2 * σ ^ 2 / 2 by simp only [Nat.cast_one, one_mul, one_pow]; ring,
    show ((ℓ : ℝ) * μ + ((1 : ℕ) : ℝ) * ((ℓ : ℝ) * σ) ^ 2) / (√2 * ((ℓ : ℝ) * σ)) =
        (μ + (ℓ : ℝ) * σ ^ 2) / (√2 * σ) by
      simp only [Nat.cast_one, one_mul]; field_simp [hℓne, hσ.ne'],
    show (2 * κ) ^ ((ℓ : ℝ) / κ) * (2 : ℝ) ^ (((ℓ : ℝ) - κ) / (2 * κ)) * σ ^ ((ℓ : ℝ) / κ) =
        (2 * (κ / (ℓ : ℝ))) ^ ((ℓ : ℝ) / κ) * (2 : ℝ) ^ (((ℓ : ℝ) - κ) / (2 * κ)) *
          ((ℓ : ℝ) * σ) ^ ((ℓ : ℝ) / κ) by
      rw [mul_right_comm ((2 * κ) ^ _), mul_right_comm ((2 * (κ / (ℓ : ℝ))) ^ _), hpow_pref]]

/-! ### 5. Non-Vacuity Evaluation and Tightness Witness -/

/-- Exact evaluation `kappaLogNormalMoment 2 1 0 1 = 3`. -/
theorem kappaLogNormalMoment_two_one_zero_one : kappaLogNormalMoment 2 1 0 1 = 3 := by
  rw [kappaLogNormalMoment_var_one]
  have hpow : (fun y : ℝ ↦ Real.kappaExp 1 y ^ 2) =
      fun y : ℝ ↦ (1 + 2 * y ^ 2) + 2 * y * √(1 + y ^ 2) := funext fun y ↦ by
    rw [Real.kappaExp_of_ne_zero one_ne_zero, div_one, Real.rpow_one, one_pow, one_mul,
      one_mul, add_sq, Real.sq_sqrt (by positivity)]; ring
  have hint_even : Integrable (fun y : ℝ ↦ 1 + 2 * y ^ 2) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add ((integrable_sq_gaussianReal 0 1).const_mul 2)
  have hint_odd : Integrable (fun y : ℝ ↦ 2 * y * √(1 + y ^ 2)) (gaussianReal 0 1) := by
    refine (((integrable_const (1 : ℝ)).add (integrable_sq_gaussianReal 0 1)).const_mul 4).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hsq : √(1 + y ^ 2) ≤ 1 + |y| :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg y, sq_abs y]⟩
    have h2y : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    dsimp; nlinarith [abs_nonneg y, sq_abs y]
  have hodd_zero : ∫ y, 2 * y * √(1 + y ^ 2) ∂gaussianReal 0 1 = 0 := by
    have hmap : (gaussianReal (0 : ℝ) 1).map (fun y ↦ -y) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    have hneg : ∫ y, 2 * y * √(1 + y ^ 2) ∂gaussianReal 0 1 =
        ∫ y, -(2 * y * √(1 + y ^ 2)) ∂gaussianReal 0 1 := by
      conv_lhs => rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)
    rw [integral_neg] at hneg; linarith
  have heven_val : ∫ y, (1 + 2 * y ^ 2) ∂gaussianReal 0 1 = 3 := by
    rw [integral_add (integrable_const (1 : ℝ)) ((integrable_sq_gaussianReal 0 1).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul]
    have hsq : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
    linarith
  rw [hpow, integral_add hint_even hint_odd, heven_val, hodd_zero, add_zero]

/-- Exact evaluation `kappaLogNormalMomentUB 2 1 0 1 = 9 / 2`. -/
theorem kappaLogNormalMomentUB_two_one_zero_one : kappaLogNormalMomentUB 2 1 0 1 = 9 / 2 := by
  have hg : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [kappaLogNormalMomentUB_def, show kappaLogNormalUpperOrder 2 1 = 1 by
    rw [kappaLogNormalUpperOrder_def]; norm_num]
  norm_num [Finset.sum_range_succ, TauCeti.Real.erf_zero, Real.Gamma_one_half_eq,
    Real.kummerM_zero_right, hg]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Exact evaluation `kappaLogNormalMomentLB 2 1 0 1 = 2 + (exp 2 / 2) * (1 - erf √2)`. -/
theorem kappaLogNormalMomentLB_two_one_zero_one :
    kappaLogNormalMomentLB 2 1 0 1 = 2 + (Real.exp 2 / 2) * (1 - TauCeti.Real.erf √2) := by
  have hg : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [kappaLogNormalMomentLB_def]
  norm_num [Real.kummerM_zero_right, hg, (Real.sqrt_eq_rpow 2).symm,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  field_simp [(by positivity : √2 ≠ 0), (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Non-vacuity chain at `(ℓ, κ, μ, σ) = (2, 1, 0, 1)`:
`2 < LB_{X;2}(1; 0, 1) ≤ m_{X;2}(1; 0, 1) = 3 < UB_{X;2}(1; 0, 1) = 9 / 2`. -/
theorem moment_bounds_witness_two_one_zero_one :
    2 < kappaLogNormalMomentLB 2 1 0 1 ∧
      kappaLogNormalMomentLB 2 1 0 1 ≤ kappaLogNormalMoment 2 1 0 1 ∧
      kappaLogNormalMoment 2 1 0 1 = 3 ∧
      kappaLogNormalMoment 2 1 0 1 < kappaLogNormalMomentUB 2 1 0 1 ∧
      kappaLogNormalMomentUB 2 1 0 1 = 9 / 2 := by
  have hbounds := kappaLogNormalMoment_bounds 0 one_pos one_pos (by decide : 2 ≠ 0)
  have hlb_gt : 2 < kappaLogNormalMomentLB 2 1 0 1 := by
    rw [kappaLogNormalMomentLB_two_one_zero_one]
    linarith [mul_pos (div_pos (Real.exp_pos 2) two_pos)
      (sub_pos.mpr (TauCeti.Real.erf_lt_one √2))]
  refine ⟨hlb_gt, hbounds.1, kappaLogNormalMoment_two_one_zero_one, ?_,
    kappaLogNormalMomentUB_two_one_zero_one⟩
  rw [kappaLogNormalMoment_two_one_zero_one, kappaLogNormalMomentUB_two_one_zero_one]; norm_num

end Papers.arxiv_2505_14713
