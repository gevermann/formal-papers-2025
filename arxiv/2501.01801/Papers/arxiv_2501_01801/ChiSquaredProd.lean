module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2501_01801.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Determinacy

/-!
# Products of Chi-Squared Variables and Gaussian Johnson–Lindenstrauss

This module formalizes the probabilistic inequalities for products of $\chi^2_k$ random variables
and Gaussian Johnson–Lindenstrauss projections from Section 3 of `main.tex`:

- `lem:chi-square-chernoff` (`main.tex:486-500`), including a counterexample to the literal
  `s > -k/2` range in the upper-tail infimum (`main.tex:494`) and the sharp repair `s > 0`, as
  well as an adaptive product-measure (Tonelli) extension used in `alg:approx-quadratic`.
- `lem:chi-squared-blow-up` (`main.tex:518-524`), proved unconditionally with
  `s = k / 4 ∈ (0, k / 2)` (avoiding the pole `Γ(0)` at `s = k / 2`).
- `thm:jl1984` (`main.tex:600-607`), proved unconditionally from the exact $\chi^2_m$ law of
  `‖G a‖_2^2 / ‖a‖_2^2` and its moment generating function.

## Main definitions

- `Papers.arxiv_2501_01801.chiSqMomentConst`: `C_{s, k} = 2^s Γ(s + k/2) / Γ(k/2)`.
- `Papers.arxiv_2501_01801.gaussianMatMeasure`: standard i.i.d. `N(0, 1)` matrix law on
  `Matrix (Fin m) (Fin d) ℝ`.

## Main results

- `Papers.arxiv_2501_01801.chi_square_chernoff_neg_s_counterexample`: refutation of the literal
  `s > -k/2` upper-tail bound of `main.tex:494` at `t = 1, k = 6, R = 2, s = -1`.
- `Papers.arxiv_2501_01801.chi_square_prod_chernoff`: sharp two-sided Chernoff bounds for
  products of i.i.d. $\chi^2_k$ variables (`lem:chi-square-chernoff`).
- `Papers.arxiv_2501_01801.adaptive_chi_square_prod_tail`: adaptive sequential Tonelli extension
  for `alg:approx-quadratic`.
- `Papers.arxiv_2501_01801.chi_squared_prod_blow_up`: `lem:chi-squared-blow-up`
  (`main.tex:518-524`).
- `Papers.arxiv_2501_01801.gaussian_johnson_lindenstrauss`: `thm:jl1984` (`main.tex:600-607`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2501_01801

/-! ### Moment Constant `C_{s, k}` and Counterexample to `s > -k/2` Upper Tail -/

/-- The moment constant `C_{s, k} = 2^s Γ(s + k/2) / Γ(k/2)` from `lem:chi-square-chernoff`
(`main.tex:498`). -/
noncomputable def chiSqMomentConst (s k : ℝ) : ℝ :=
  (2 : ℝ) ^ s * Real.Gamma (s + k / 2) / Real.Gamma (k / 2)

/-- `chiSqMomentConst s k > 0` for `k > 0` and `s > -k / 2`. -/
theorem chiSqMomentConst_pos {s k : ℝ} (hk : 0 < k) (hs : -(k / 2) < s) :
    0 < chiSqMomentConst s k := by
  unfold chiSqMomentConst
  have h1 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have h2 : 0 < Real.Gamma (s + k / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- The `s`-th moment of `χ^2_k` equals `chiSqMomentConst s k` for `s > -k / 2`. -/
theorem integral_rpow_chiSquaredMeasure_eq {s k : ℝ} (hk : 0 < k) (hs : -(k / 2) < s) :
    ∫ x : ℝ, x ^ s ∂chiSquaredMeasure k = chiSqMomentConst s k := by
  rw [integral_rpow_chiSquaredMeasure hk hs, chiSqMomentConst, add_comm]

/-- Lebesgue integral form of the `s`-th moment of `χ^2_k` on `ℝ≥0∞`. -/
theorem lintegral_rpow_chiSquaredMeasure_eq {s k : ℝ} (hk : 0 < k) (hs : -(k / 2) < s) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ s) ∂chiSquaredMeasure k =
      ENNReal.ofReal (chiSqMomentConst s k) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ s) (chiSquaredMeasure k) :=
    (integrable_rpow_chiSquaredMeasure_iff hk s).mpr hs
  have hae : 0 ≤ᵐ[chiSquaredMeasure k] fun x : ℝ ↦ x ^ s :=
    (ae_pos_chiSquaredMeasure hk).mono fun x hx ↦ (Real.rpow_pos_of_pos hx s).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, integral_rpow_chiSquaredMeasure_eq hk hs]

/-- Exact evaluation `chiSqMomentConst (-1) 6 = 1 / 4`. -/
theorem chiSqMomentConst_neg_one_six : chiSqMomentConst (-1) 6 = 1 / 4 := by
  unfold chiSqMomentConst
  have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg_one]; norm_num
  have hg2 : Real.Gamma ((-1 : ℝ) + 6 / 2) = 1 := by
    rw [show (-1 : ℝ) + 6 / 2 = (2 : ℝ) by norm_num,
      show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg3 : Real.Gamma (6 / 2 : ℝ) = 2 := by
    rw [show (6 / 2 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [h2, hg2, hg3]
  norm_num

/-- **Counterexample to the literal `s > -k / 2` upper-tail infimum in `lem:chi-square-chernoff`
(`main.tex:494`)**: at `t = 1, k = 6, R = 2, s = -1`, we have `-6 / 2 < -1`, yet
`C_{-1, 6}^1 * 2^{-(-1)} = 1 / 2 < 5 / (2 e) = Pr_{X ~ χ^2_6}[X ≥ 2]`. -/
theorem chi_square_chernoff_neg_s_counterexample :
    -(6 / 2 : ℝ) < (-1 : ℝ) ∧
    (chiSqMomentConst (-1) 6) ^ 1 * (2 : ℝ) ^ (-(-1 : ℝ)) <
      (chiSquaredMeasure 6).real {x : ℝ | (2 : ℝ) ≤ x} := by
  refine ⟨by norm_num, ?_⟩
  have hlhs : (chiSqMomentConst (-1) 6) ^ 1 * (2 : ℝ) ^ (-(-1 : ℝ)) = 1 / 2 := by
    rw [pow_one, chiSqMomentConst_neg_one_six, neg_neg, Real.rpow_one]
    norm_num
  rw [hlhs]
  -- Lower-bound `(chiSquaredMeasure 6).real (Set.Ici 2)` via the density integral on `[2, 10]`.
  have h6 : (0 : ℝ) < 6 := by norm_num
  let _ : IsProbabilityMeasure (chiSquaredMeasure 6) :=
    isProbabilityMeasure_chiSquaredMeasure h6.le
  have hpdf_eq : ∀ x : ℝ, 0 ≤ x →
      chiSquaredPDFReal 6 x = x ^ 2 * Real.exp (-x / 2) / 16 := by
    intro x hx
    rw [chiSquaredPDFReal_of_nonneg hx]
    have hpow : x ^ ((6 : ℝ) / 2 - 1) = x ^ (2 : ℕ) := by
      rw [show (6 : ℝ) / 2 - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have h2 : (2 : ℝ) ^ ((6 : ℝ) / 2) = 8 := by
      rw [show (6 : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hg : Real.Gamma (6 / 2 : ℝ) = 2 := by
      rw [show (6 / 2 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hpow, h2, hg]
    ring
  -- Antiderivative `F(x) = -(1 + x / 2 + x^2 / 8) * exp (-x / 2)` has `F'(x) = x^2 exp(-x/2)/16`.
  let F : ℝ → ℝ := fun x ↦ -(1 + x / 2 + x ^ 2 / 8) * Real.exp (-x / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (x ^ 2 * Real.exp (-x / 2) / 16) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + t / 2 + t ^ 2 / 8)) (-(1 / 2 + x / 4)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have hb : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 8) ((2 * x ^ (2 - 1)) / 8) x :=
        (hasDerivAt_pow 2 x).div_const 8
      convert ((ha.add hb).add hc).neg using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
        (Real.exp (-x / 2) * (-(1 / 2))) x := by
      have hu : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2)) x :=
        ((hasDerivAt_id x).neg.div_const 2).congr_deriv (by ring)
      exact hu.exp
    convert h1.mul h2 using 1
    ring
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * Real.exp (-x / 2) / 16) := by fun_prop
  have hint_210 : ∫ x in (2 : ℝ)..(10 : ℝ), (x ^ 2 * Real.exp (-x / 2) / 16) = F 10 - F 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable 2 10)
  have hsub : Set.Ioc (2 : ℝ) 10 ⊆ {x : ℝ | (2 : ℝ) ≤ x} := fun x hx ↦ hx.1.le
  have hmeas_le : (chiSquaredMeasure 6).real (Set.Ioc (2 : ℝ) 10) ≤
      (chiSquaredMeasure 6).real {x : ℝ | (2 : ℝ) ≤ x} :=
    measureReal_mono hsub
  have hIoc_eq : (chiSquaredMeasure 6).real (Set.Ioc (2 : ℝ) 10) =
      ∫ x in (2 : ℝ)..(10 : ℝ), (x ^ 2 * Real.exp (-x / 2) / 16) := by
    rw [Measure.real, chiSquaredMeasure_eq_withDensity h6,
      withDensity_apply _ measurableSet_Ioc]
    simp_rw [chiSquaredPDF_eq_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [ENNReal.toReal_ofReal]
      · rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 10)]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hpdf_eq x (by linarith [hx.1])
      · exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦ chiSquaredPDFReal_nonneg h6.le x
    · refine IntegrableOn.congr_fun (hcont.integrableOn_Ioc) (fun x hx ↦ ?_) measurableSet_Ioc
      exact (hpdf_eq x (by linarith [hx.1])).symm
    · exact Filter.Eventually.of_forall fun x ↦ chiSquaredPDFReal_nonneg h6.le x
  -- Evaluate `F 10 - F 2 = (5 / 2) * exp(-1) - (37 / 2) * exp(-5) > 1 / 2`.
  have hval : F 10 - F 2 = (5 / 2 : ℝ) * Real.exp (-1) - (37 / 2 : ℝ) * Real.exp (-5) := by
    simp only [F]
    norm_num
    ring
  have hgt : (1 / 2 : ℝ) < (5 / 2 : ℝ) * Real.exp (-1) - (37 / 2 : ℝ) * Real.exp (-5) := by
    have he_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_hi : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hinv1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hinv5 : Real.exp (-5) = ((Real.exp 1) ^ 5)⁻¹ := by
      rw [Real.exp_neg, show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hinv1, hinv5]
    have h1 : (1 / 2.72 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ hpos he_hi
    have h5_pow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
    have h5 : ((Real.exp 1) ^ 5)⁻¹ < (1 / (2.71 : ℝ) ^ 5) := by
      rw [one_div]; exact inv_strictAnti₀ (by positivity) h5_pow
    linarith
  linarith [hmeas_le, hIoc_eq, hint_210, hval, hgt]

/-! ### Repaired Lemma `lem:chi-square-chernoff` (Independent and Adaptive Forms) -/

/-- Helper: finite products of nonnegative reals distribute over `Real.rpow`. -/
private theorem finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (q : ℝ) :
    (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, (f i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exact `q`-th moment of a product of `t` i.i.d. `χ^2_k` variables on the product space
`Measure.pi (fun _ : Fin t ↦ chiSquaredMeasure k)`. -/
theorem lintegral_prod_rpow_chiSquaredMeasure {t : ℕ} {k q : ℝ} (hk : 0 < k) (hq : -(k / 2) < q) :
    ∫⁻ x : Fin t → ℝ, ENNReal.ofReal ((∏ i : Fin t, x i) ^ q)
        ∂Measure.pi (fun _ : Fin t ↦ chiSquaredMeasure k) =
      ENNReal.ofReal ((chiSqMomentConst q k) ^ t) := by
  let μ := Measure.pi (fun _ : Fin t ↦ chiSquaredMeasure k)
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  have hae_pos : ∀ᵐ x ∂μ, ∀ i : Fin t, 0 < x i :=
    Filter.eventually_all.2 fun i ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure hk)
  have hcongr : (fun x : Fin t → ℝ ↦ ENNReal.ofReal ((∏ i : Fin t, x i) ^ q)) =ᵐ[μ]
      (fun x : Fin t → ℝ ↦ ∏ i : Fin t, ENNReal.ofReal ((x i) ^ q)) := by
    refine hae_pos.mono fun x hx ↦ ?_
    dsimp only
    rw [finset_prod_rpow_of_nonneg _ _ (fun i _ ↦ (hx i).le),
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hx i) q).le]
  rw [lintegral_congr_ae hcongr,
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin t ↦ chiSquaredMeasure k)
      (f := fun _ x ↦ ENNReal.ofReal (x ^ q)) (fun _ ↦ by fun_prop)]
  simp_rw [lintegral_rpow_chiSquaredMeasure_eq hk hq]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (chiSqMomentConst_pos hk hq).le]

/-- **Repaired Lemma `lem:chi-square-chernoff` (`main.tex:486-500`)**:
For `t` i.i.d. `χ^2_k` variables (`k > 0`) and `R > 0`:
1. Lower tail: for every `s ∈ (0, k / 2)`, `Pr[∏ X_i ≤ R⁻¹] ≤ C_{-s, k}^t * R^{-s}`.
2. Upper tail (repaired from `s > -k/2` to `s > 0`): for every `s > 0`,
   `Pr[∏ X_i ≥ R] ≤ C_{s, k}^t * R^{-s}`. -/
theorem chi_square_prod_chernoff {t : ℕ} {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    let μ := Measure.pi (fun _ : Fin t ↦ chiSquaredMeasure k)
    (∀ s : ℝ, 0 < s → s < k / 2 →
      μ.real {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ≤
        (chiSqMomentConst (-s) k) ^ t * R ^ (-s)) ∧
    (∀ s : ℝ, 0 < s →
      μ.real {x : Fin t → ℝ | R ≤ ∏ i : Fin t, x i} ≤
        (chiSqMomentConst s k) ^ t * R ^ (-s)) := by
  intro μ
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  have hae_pos : ∀ᵐ x ∂μ, ∀ i : Fin t, 0 < x i :=
    Filter.eventually_all.2 fun i ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure hk)
  constructor
  · intro s hs hsk
    have hRs_pos : 0 < R ^ s := Real.rpow_pos_of_pos hR s
    have hset : {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ∩ {x | ∀ i, 0 < x i} ⊆
        {x : Fin t → ℝ | ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ i : Fin t, x i) ^ (-s))} := by
      rintro x ⟨hle, hpos⟩
      simp only [Set.mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp_pos : 0 < ∏ i : Fin t, x i := Finset.prod_pos fun i _ ↦ hpos i
      calc R ^ s = (R⁻¹) ^ (-s) := by
            rw [Real.inv_rpow hR.le, Real.rpow_neg hR.le, inv_inv]
        _ ≤ (∏ i : Fin t, x i) ^ (-s) := by
            rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (inv_pos.mpr hR).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos s)
              (Real.rpow_le_rpow hp_pos.le hle hs.le)
    have hmu_eq : μ {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} =
        μ ({x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ∩ {x | ∀ i, 0 < x i}) := by
      symm
      exact measure_congr (hae_pos.mono fun x hx ↦ by simp [hx])
    have hprod_meas : Measurable (fun x : Fin t → ℝ ↦ ∏ i : Fin t, x i) :=
      Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (ENNReal.measurable_ofReal.comp (hprod_meas.pow_const (-s))).aemeasurable
      (ENNReal.ofReal (R ^ s))
    have hle_enn : ENNReal.ofReal (R ^ s) * μ {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ≤
        ENNReal.ofReal ((chiSqMomentConst (-s) k) ^ t) := by
      calc ENNReal.ofReal (R ^ s) * μ {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹}
          = ENNReal.ofReal (R ^ s) *
              μ ({x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ∩ {x | ∀ i, 0 < x i}) := by rw [hmu_eq]
        _ ≤ ENNReal.ofReal (R ^ s) *
              μ {x : Fin t → ℝ |
                ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ i : Fin t, x i) ^ (-s))} :=
            mul_le_mul_right (measure_mono hset) _
        _ ≤ ∫⁻ x, ENNReal.ofReal ((∏ i : Fin t, x i) ^ (-s)) ∂μ := hmarkov
        _ = ENNReal.ofReal ((chiSqMomentConst (-s) k) ^ t) :=
            lintegral_prod_rpow_chiSquaredMeasure hk (by linarith)
    have hfin : μ {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ≠ ⊤ := measure_ne_top _ _
    have hreal : R ^ s * μ.real {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹} ≤
        (chiSqMomentConst (-s) k) ^ t := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hRs_pos.le,
        ENNReal.toReal_ofReal (pow_nonneg (chiSqMomentConst_pos hk (by linarith)).le t)] at hto
      exact hto
    calc μ.real {x : Fin t → ℝ | ∏ i : Fin t, x i ≤ R⁻¹}
        ≤ (chiSqMomentConst (-s) k) ^ t / R ^ s := (le_div_iff₀' hRs_pos).mpr hreal
      _ = (chiSqMomentConst (-s) k) ^ t * R ^ (-s) := by
          rw [div_eq_mul_inv, Real.rpow_neg hR.le]
  · intro s hs
    have hRs_pos : 0 < R ^ s := Real.rpow_pos_of_pos hR s
    have hset : {x : Fin t → ℝ | R ≤ ∏ i : Fin t, x i} ⊆
        {x : Fin t → ℝ | ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ i : Fin t, x i) ^ s)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR.le hx hs.le)
    have hprod_meas : Measurable (fun x : Fin t → ℝ ↦ ∏ i : Fin t, x i) :=
      Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (ENNReal.measurable_ofReal.comp (hprod_meas.pow_const s)).aemeasurable
      (ENNReal.ofReal (R ^ s))
    have hle_enn : ENNReal.ofReal (R ^ s) * μ {x : Fin t → ℝ | R ≤ ∏ i : Fin t, x i} ≤
        ENNReal.ofReal ((chiSqMomentConst s k) ^ t) := by
      calc ENNReal.ofReal (R ^ s) * μ {x : Fin t → ℝ | R ≤ ∏ i : Fin t, x i}
          ≤ ENNReal.ofReal (R ^ s) *
              μ {x : Fin t → ℝ |
                ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ i : Fin t, x i) ^ s)} :=
            mul_le_mul_right (measure_mono hset) _
        _ ≤ ∫⁻ x, ENNReal.ofReal ((∏ i : Fin t, x i) ^ s) ∂μ := hmarkov
        _ = ENNReal.ofReal ((chiSqMomentConst s k) ^ t) :=
            lintegral_prod_rpow_chiSquaredMeasure hk (by linarith)
    have hreal : R ^ s * μ.real {x : Fin t → ℝ | R ≤ ∏ i : Fin t, x i} ≤
        (chiSqMomentConst s k) ^ t := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hRs_pos.le,
        ENNReal.toReal_ofReal (pow_nonneg (chiSqMomentConst_pos hk (by linarith)).le t)] at hto
      exact hto
    calc μ.real {x : Fin t → ℝ | R ≤ ∏ i : Fin t, x i}
        ≤ (chiSqMomentConst s k) ^ t / R ^ s := (le_div_iff₀' hRs_pos).mpr hreal
      _ = (chiSqMomentConst s k) ^ t * R ^ (-s) := by
          rw [div_eq_mul_inv, Real.rpow_neg hR.le]

/-- Adaptive sequential Tonelli moment identity: if on a product probability space
`Measure.pi P` over `Fin t`, each factor `Y j` depends only on coordinates `0, …, j` and for
every fixed prefix `ω_{< j}` the slice `ω_j ↦ Y j (ω_{< j}, ω_j)` has law `chiSquaredMeasure k`,
then the product `∏ j, Y j` has the exact same `q`-th moment `(chiSqMomentConst q k)^t` as an
i.i.d. product of `t` `χ^2_k` variables. -/
theorem adaptive_chi_square_prod_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k q : ℝ} (hk : 0 < k) (hq : -(k / 2) < q) :
    ∀ (t : ℕ) (Y : Fin t → (Fin t → Ω) → ℝ),
      (∀ j, Measurable (Y j)) →
      (∀ (j : Fin t) (ω₁ ω₂ : Fin t → Ω),
        (∀ r : Fin t, r.val ≤ j.val → ω₁ r = ω₂ r) → Y j ω₁ = Y j ω₂) →
      (∀ (j : Fin t) (ω : Fin t → Ω),
        HasLaw (fun x : Ω ↦ Y j (Function.update ω j x)) (chiSquaredMeasure k) P) →
      (∀ᵐ ω ∂Measure.pi (fun _ : Fin t ↦ P), ∀ j : Fin t, 0 < Y j ω) ∧
      ∫⁻ ω : Fin t → Ω, ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ q)
          ∂Measure.pi (fun _ : Fin t ↦ P) =
        ENNReal.ofReal ((chiSqMomentConst q k) ^ t) := by
  intro t
  induction t with
  | zero =>
    intro Y _ _ _
    constructor
    · exact Filter.Eventually.of_forall fun _ j ↦ Fin.elim0 j
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.one_rpow, pow_zero,
        ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
  | succ t ih =>
    intro Y hYmeas hYadapt hYlaw
    -- Split `Fin (t + 1) → Ω` into the prefix `Fin t → Ω` and the last coordinate `Ω`.
    let splitEquiv : (Fin (t + 1) → Ω) ≃ᵐ Ω × (Fin t → Ω) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ω) (Fin.last t)
    have hmp : MeasurePreserving splitEquiv (Measure.pi fun _ : Fin (t + 1) ↦ P)
        (P.prod (Measure.pi fun _ : Fin t ↦ P)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P) (Fin.last t)
    -- Define the restricted prefix variables `Y' j (u : Fin t → Ω)` using an arbitrary dummy last
    -- coordinate `ω₀` (which `Y (castSucc j)` does not depend on by `hYadapt`).
    have hneΩ : Nonempty Ω := by
      by_contra h
      have : IsEmpty Ω := not_nonempty_iff.mp h
      have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
      have h1 : P Set.univ = 1 := measure_univ
      rw [hemp, measure_empty] at h1
      exact zero_ne_one h1
    let ω₀ : Ω := Classical.arbitrary Ω
    let extPrefix : (Fin t → Ω) → (Fin (t + 1) → Ω) := fun u ↦ splitEquiv.symm (ω₀, u)
    let Y' : Fin t → (Fin t → Ω) → ℝ := fun j u ↦ Y j.castSucc (extPrefix u)
    have hY'_eq : ∀ (j : Fin t) (x : Ω) (u : Fin t → Ω),
        Y j.castSucc (splitEquiv.symm (x, u)) = Y' j u := by
      intro j x u
      refine hYadapt j.castSucc _ _ fun r hr ↦ ?_
      have hr_lt : r.val < t := Nat.lt_of_le_of_lt hr j.isLt
      have hr_ne : r ≠ Fin.last t := fun h ↦ by subst h; simp at hr_lt
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr_ne
      simp [splitEquiv, extPrefix]
    have hY'meas : ∀ j, Measurable (Y' j) := fun j ↦
      (hYmeas j.castSucc).comp (splitEquiv.symm.measurable.comp
        (measurable_const.prodMk measurable_id))
    have hY'adapt : ∀ (j : Fin t) (u₁ u₂ : Fin t → Ω),
        (∀ r : Fin t, r.val ≤ j.val → u₁ r = u₂ r) → Y' j u₁ = Y' j u₂ := by
      intro j u₁ u₂ hu
      refine hYadapt j.castSucc _ _ fun r hr ↦ ?_
      have hr_lt : r.val < t := Nat.lt_of_le_of_lt hr j.isLt
      have hr_ne : r ≠ Fin.last t := fun h ↦ by subst h; simp at hr_lt
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr_ne
      simp only [splitEquiv, extPrefix, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
      have h1 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) ω₀ u₁ r'.castSucc =
          u₁ r' := by simp
      have h2 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) ω₀ u₂ r'.castSucc =
          u₂ r' := by simp
      rw [h1, h2]
      exact hu r' hr
    have hY'law : ∀ (j : Fin t) (u : Fin t → Ω),
        HasLaw (fun x : Ω ↦ Y' j (Function.update u j x)) (chiSquaredMeasure k) P := by
      intro j u
      have hfun : (fun x : Ω ↦ Y' j (Function.update u j x)) =
          (fun x : Ω ↦ Y j.castSucc (Function.update (extPrefix u) j.castSucc x)) := by
        funext x
        refine hYadapt j.castSucc _ _ fun r hr ↦ ?_
        have hr_lt : r.val < t := Nat.lt_of_le_of_lt hr j.isLt
        have hr_ne : r ≠ Fin.last t := fun h ↦ by subst h; simp at hr_lt
        obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr_ne
        by_cases hre : r' = j
        · subst hre
          simp only [splitEquiv, extPrefix, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply]
          have h1 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) ω₀
              (Function.update u r' x) r'.castSucc = Function.update u r' x r' := by simp
          rw [h1, Function.update_self, Function.update_self]
        · have hne' : r'.castSucc ≠ j.castSucc := fun h ↦ hre (Fin.castSucc_injective t h)
          simp only [splitEquiv, extPrefix, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Function.update_of_ne hne']
          have h1 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) ω₀
              (Function.update u j x) r'.castSucc = Function.update u j x r' := by
            simp [Function.update_of_ne hne', Function.update_of_ne hre]
          have h2 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) ω₀ u r'.castSucc =
              u r' := by simp
          rw [h1, h2, Function.update_of_ne hre]
      rw [hfun]
      exact hYlaw j.castSucc (extPrefix u)
    have hih := ih Y' hY'meas hY'adapt hY'law
    -- On `P × Measure.pi P`, for every fixed `u`, `x ↦ Y (Fin.last t) (splitEquiv.symm (x, u))`
    -- equals `x ↦ Y (Fin.last t) (Function.update (extPrefix u) (Fin.last t) x)` with law `χ^2_k`.
    have hlast_eq : ∀ (x : Ω) (u : Fin t → Ω),
        splitEquiv.symm (x, u) = Function.update (extPrefix u) (Fin.last t) x := by
      intro x u
      ext r
      by_cases hr : r = Fin.last t
      · subst hr
        simp [splitEquiv, extPrefix]
      · obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
        simp only [splitEquiv, extPrefix, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Function.update_of_ne hr]
        have h1 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) ω₀ u r'.castSucc =
            u r' := by simp
        have h2 : Fin.insertNth (α := fun _ : Fin (t + 1) ↦ Ω) (Fin.last t) x u r'.castSucc =
            u r' := by simp
        rw [h1, h2]
    have hlast_law : ∀ u : Fin t → Ω,
        HasLaw (fun x : Ω ↦ Y (Fin.last t) (splitEquiv.symm (x, u))) (chiSquaredMeasure k) P := by
      intro u
      have heq : (fun x : Ω ↦ Y (Fin.last t) (splitEquiv.symm (x, u))) =
          (fun x : Ω ↦ Y (Fin.last t) (Function.update (extPrefix u) (Fin.last t) x)) :=
        funext fun x ↦ by rw [hlast_eq x u]
      rw [heq]
      exact hYlaw (Fin.last t) (extPrefix u)
    -- Almost everywhere positivity on `Fin (t + 1) → Ω`.
    have hae_prod : ∀ᵐ p : Ω × (Fin t → Ω) ∂P.prod (Measure.pi fun _ : Fin t ↦ P),
        ∀ j : Fin (t + 1), 0 < Y j (splitEquiv.symm p) := by
      have h1 : ∀ᵐ p : Ω × (Fin t → Ω) ∂P.prod (Measure.pi fun _ : Fin t ↦ P),
          ∀ j : Fin t, 0 < Y' j p.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hih.1
      have h2 : ∀ᵐ p : Ω × (Fin t → Ω) ∂P.prod (Measure.pi fun _ : Fin t ↦ P),
          0 < Y (Fin.last t) (splitEquiv.symm p) := by
        rw [ae_iff]
        have hbad_meas : MeasurableSet
            {p : Ω × (Fin t → Ω) | ¬ 0 < Y (Fin.last t) (splitEquiv.symm p)} :=
          (measurableSet_lt measurable_const
            ((hYmeas (Fin.last t)).comp splitEquiv.symm.measurable)).compl
        rw [Measure.prod_apply_symm hbad_meas]
        have hslice : ∀ u : Fin t → Ω,
            P ((fun x : Ω ↦ (x, u)) ⁻¹'
              {p : Ω × (Fin t → Ω) | ¬ 0 < Y (Fin.last t) (splitEquiv.symm p)}) = 0 := by
          intro u
          have hae_chi := ae_pos_chiSquaredMeasure hk
          rw [← (hlast_law u).map_eq] at hae_chi
          have hae_u := ae_of_ae_map (hlast_law u).aemeasurable hae_chi
          exact ae_iff.mp hae_u
        trans ∫⁻ _u : Fin t → Ω, (0 : ℝ≥0∞) ∂Measure.pi fun _ : Fin t ↦ P
        · exact lintegral_congr fun u ↦ hslice u
        · exact lintegral_zero
      filter_upwards [h1, h2] with ⟨x, u⟩ hu hx j
      refine Fin.lastCases ?_ ?_ j
      · exact hx
      · intro j'; rw [hY'_eq j' x u]; exact hu j'
    have hae_pos : ∀ᵐ ω ∂Measure.pi (fun _ : Fin (t + 1) ↦ P), ∀ j : Fin (t + 1), 0 < Y j ω := by
      have := hmp.quasiMeasurePreserving.ae hae_prod
      refine this.mono fun ω hω j ↦ ?_
      simpa using hω j
    refine ⟨hae_pos, ?_⟩
    -- Compute the `q`-th moment via `hmp` + Tonelli (`lintegral_prod_symm`).
    have htransfer :
        ∫⁻ ω : Fin (t + 1) → Ω, ENNReal.ofReal ((∏ j : Fin (t + 1), Y j ω) ^ q)
            ∂Measure.pi (fun _ : Fin (t + 1) ↦ P) =
          ∫⁻ p : Ω × (Fin t → Ω),
            ENNReal.ofReal ((∏ j : Fin (t + 1), Y j (splitEquiv.symm p)) ^ q)
              ∂P.prod (Measure.pi fun _ : Fin t ↦ P) := by
      rw [← hmp.map_eq, lintegral_map (by fun_prop) splitEquiv.measurable]
      simp
    rw [htransfer]
    have hsplit_ae :
        (fun p : Ω × (Fin t → Ω) ↦
          ENNReal.ofReal ((∏ j : Fin (t + 1), Y j (splitEquiv.symm p)) ^ q)) =ᵐ[
          P.prod (Measure.pi fun _ : Fin t ↦ P)]
        (fun p : Ω × (Fin t → Ω) ↦
          ENNReal.ofReal ((∏ j : Fin t, Y' j p.2) ^ q) *
            ENNReal.ofReal ((Y (Fin.last t) (splitEquiv.symm p)) ^ q)) := by
      refine hae_prod.mono fun ⟨x, u⟩ hpos ↦ ?_
      dsimp only
      rw [Fin.prod_univ_castSucc]
      simp_rw [hY'_eq _ x u]
      have h1 : 0 ≤ ∏ j : Fin t, Y' j u := Finset.prod_nonneg fun j _ ↦ by
        rw [← hY'_eq j x u]; exact (hpos j.castSucc).le
      have h2 : 0 ≤ Y (Fin.last t) (splitEquiv.symm (x, u)) := (hpos (Fin.last t)).le
      rw [Real.mul_rpow h1 h2, ENNReal.ofReal_mul (Real.rpow_nonneg h1 q)]
    rw [lintegral_congr_ae hsplit_ae, lintegral_prod_symm _ (by fun_prop)]
    have hinner : ∀ u : Fin t → Ω,
        ∫⁻ x : Ω, ENNReal.ofReal ((∏ j : Fin t, Y' j u) ^ q) *
            ENNReal.ofReal ((Y (Fin.last t) (splitEquiv.symm (x, u))) ^ q) ∂P =
          ENNReal.ofReal ((∏ j : Fin t, Y' j u) ^ q) * ENNReal.ofReal (chiSqMomentConst q k) := by
      intro u
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      have hmap : ∫⁻ x : Ω, ENNReal.ofReal ((Y (Fin.last t) (splitEquiv.symm (x, u))) ^ q) ∂P =
          ∫⁻ y : ℝ, ENNReal.ofReal (y ^ q) ∂chiSquaredMeasure k := by
        rw [← (hlast_law u).map_eq]
        symm
        exact lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ q)) (by fun_prop)
          ((hYmeas (Fin.last t)).comp
            (splitEquiv.symm.measurable.comp (measurable_id.prodMk measurable_const)))
      rw [hmap, lintegral_rpow_chiSquaredMeasure_eq hk hq]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (by fun_prop), hih.2, ← ENNReal.ofReal_mul
      (pow_nonneg (chiSqMomentConst_pos hk hq).le t), pow_succ]

/-- Adaptive sequential two-sided tail bound generalizing `lem:chi-square-chernoff` to the
adaptive $\chi^2_k$ products arising in `alg:approx-quadratic`. -/
theorem adaptive_chi_square_prod_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℕ} {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (Y : Fin t → (Fin t → Ω) → ℝ)
    (hYmeas : ∀ j, Measurable (Y j))
    (hYadapt : ∀ (j : Fin t) (ω₁ ω₂ : Fin t → Ω),
      (∀ r : Fin t, r.val ≤ j.val → ω₁ r = ω₂ r) → Y j ω₁ = Y j ω₂)
    (hYlaw : ∀ (j : Fin t) (ω : Fin t → Ω),
      HasLaw (fun x : Ω ↦ Y j (Function.update ω j x)) (chiSquaredMeasure k) P) :
    let μ := Measure.pi (fun _ : Fin t ↦ P)
    (∀ s : ℝ, 0 < s → s < k / 2 →
      μ.real {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} ≤ (chiSqMomentConst (-s) k) ^ t * R ^ (-s)) ∧
    (∀ s : ℝ, 0 < s →
      μ.real {ω | R ≤ ∏ j : Fin t, Y j ω} ≤ (chiSqMomentConst s k) ^ t * R ^ (-s)) := by
  intro μ
  constructor
  · intro s hs hsk
    obtain ⟨hae_pos, hmom⟩ := adaptive_chi_square_prod_lintegral hk (q := -s) (by linarith) t Y
      hYmeas hYadapt hYlaw
    have hRs_pos : 0 < R ^ s := Real.rpow_pos_of_pos hR s
    have hset : {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} ∩ {ω | ∀ j, 0 < Y j ω} ⊆
        {ω | ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ (-s))} := by
      rintro ω ⟨hle, hpos⟩
      simp only [Set.mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp_pos : 0 < ∏ j : Fin t, Y j ω := Finset.prod_pos fun j _ ↦ hpos j
      calc R ^ s = (R⁻¹) ^ (-s) := by rw [Real.inv_rpow hR.le, Real.rpow_neg hR.le, inv_inv]
        _ ≤ (∏ j : Fin t, Y j ω) ^ (-s) := by
            rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (inv_pos.mpr hR).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos s)
              (Real.rpow_le_rpow hp_pos.le hle hs.le)
    have hmu_eq : μ {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} =
        μ ({ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} ∩ {ω | ∀ j, 0 < Y j ω}) :=
      (measure_congr (hae_pos.mono fun ω hω ↦ by simp [hω])).symm
    have hprod_meas : Measurable (fun ω : Fin t → Ω ↦ ∏ j : Fin t, Y j ω) :=
      Finset.measurable_prod _ fun j _ ↦ hYmeas j
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (ENNReal.measurable_ofReal.comp (hprod_meas.pow_const (-s))).aemeasurable
      (ENNReal.ofReal (R ^ s))
    have hle_enn : ENNReal.ofReal (R ^ s) * μ {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} ≤
        ENNReal.ofReal ((chiSqMomentConst (-s) k) ^ t) := by
      calc ENNReal.ofReal (R ^ s) * μ {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹}
          = ENNReal.ofReal (R ^ s) *
              μ ({ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} ∩ {ω | ∀ j, 0 < Y j ω}) := by rw [hmu_eq]
        _ ≤ ENNReal.ofReal (R ^ s) *
              μ {ω | ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ (-s))} :=
            mul_le_mul_right (measure_mono hset) _
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ (-s)) ∂μ := hmarkov
        _ = ENNReal.ofReal ((chiSqMomentConst (-s) k) ^ t) := hmom
    have hreal : R ^ s * μ.real {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹} ≤
        (chiSqMomentConst (-s) k) ^ t := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hRs_pos.le,
        ENNReal.toReal_ofReal (pow_nonneg (chiSqMomentConst_pos hk (by linarith)).le t)] at hto
      exact hto
    calc μ.real {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹}
        ≤ (chiSqMomentConst (-s) k) ^ t / R ^ s := (le_div_iff₀' hRs_pos).mpr hreal
      _ = (chiSqMomentConst (-s) k) ^ t * R ^ (-s) := by rw [div_eq_mul_inv, Real.rpow_neg hR.le]
  · intro s hs
    obtain ⟨_, hmom⟩ := adaptive_chi_square_prod_lintegral hk (q := s) (by linarith) t Y
      hYmeas hYadapt hYlaw
    have hRs_pos : 0 < R ^ s := Real.rpow_pos_of_pos hR s
    have hset : {ω | R ≤ ∏ j : Fin t, Y j ω} ⊆
        {ω | ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ s)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR.le hω hs.le)
    have hprod_meas : Measurable (fun ω : Fin t → Ω ↦ ∏ j : Fin t, Y j ω) :=
      Finset.measurable_prod _ fun j _ ↦ hYmeas j
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (ENNReal.measurable_ofReal.comp (hprod_meas.pow_const s)).aemeasurable
      (ENNReal.ofReal (R ^ s))
    have hle_enn : ENNReal.ofReal (R ^ s) * μ {ω | R ≤ ∏ j : Fin t, Y j ω} ≤
        ENNReal.ofReal ((chiSqMomentConst s k) ^ t) := by
      calc ENNReal.ofReal (R ^ s) * μ {ω | R ≤ ∏ j : Fin t, Y j ω}
          ≤ ENNReal.ofReal (R ^ s) *
              μ {ω | ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ s)} :=
            mul_le_mul_right (measure_mono hset) _
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((∏ j : Fin t, Y j ω) ^ s) ∂μ := hmarkov
        _ = ENNReal.ofReal ((chiSqMomentConst s k) ^ t) := hmom
    have hreal : R ^ s * μ.real {ω | R ≤ ∏ j : Fin t, Y j ω} ≤ (chiSqMomentConst s k) ^ t := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hRs_pos.le,
        ENNReal.toReal_ofReal (pow_nonneg (chiSqMomentConst_pos hk (by linarith)).le t)] at hto
      exact hto
    calc μ.real {ω | R ≤ ∏ j : Fin t, Y j ω}
        ≤ (chiSqMomentConst s k) ^ t / R ^ s := (le_div_iff₀' hRs_pos).mpr hreal
      _ = (chiSqMomentConst s k) ^ t * R ^ (-s) := by rw [div_eq_mul_inv, Real.rpow_neg hR.le]

/-! ### Lemma `lem:chi-squared-blow-up` (`main.tex:518-524`) -/

/-- Explicit degree-of-freedom parameter `k = max 4 ⌈4 (p + 2) / θ⌉₊` (`O(p / θ)`) for
`lem:chi-squared-blow-up`, using `s = k / 4 ∈ (0, k / 2)` (repairing the `s = k / 2` pole slip in
the paper's proof). -/
noncomputable def blowUpDof (θ p : ℝ) : ℕ :=
  max 4 ⌈4 * (p + 2) / θ⌉₊

/-- Explicit round-count constant `c(θ, p) > 0` for `lem:chi-squared-blow-up`. -/
noncomputable def blowUpConst (θ p : ℝ) : ℝ :=
  let k : ℝ := (blowUpDof θ p : ℝ)
  let s : ℝ := k / 4
  let M : ℝ := max (chiSqMomentConst (-s) k) (max (chiSqMomentConst s k) (Real.exp 1))
  1 / Real.log M

/-- `blowUpConst θ p > 0` for all `θ, p`. -/
theorem blowUpConst_pos (θ p : ℝ) : 0 < blowUpConst θ p := by
  unfold blowUpConst
  dsimp only
  set k : ℝ := (blowUpDof θ p : ℝ)
  set s : ℝ := k / 4
  set M : ℝ := max (chiSqMomentConst (-s) k) (max (chiSqMomentConst s k) (Real.exp 1))
  have hMe : Real.exp 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog_ge : (1 : ℝ) ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hMe
  exact div_pos one_pos (by linarith)

/-- `blowUpConst θ p ≤ 1` for all `θ, p`. -/
theorem blowUpConst_le_one (θ p : ℝ) : blowUpConst θ p ≤ 1 := by
  unfold blowUpConst
  dsimp only
  set k : ℝ := (blowUpDof θ p : ℝ)
  set s : ℝ := k / 4
  set M : ℝ := max (chiSqMomentConst (-s) k) (max (chiSqMomentConst s k) (Real.exp 1))
  have hMe : Real.exp 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog_ge : (1 : ℝ) ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hMe
  exact div_le_one_of_le₀ hlog_ge (by linarith)

/-- Core numerical reduction turning the two-sided Chernoff bounds at `s = k / 4` into a
`≤ n^(-p)` failure bound for any `t ≤ blowUpConst θ p * log n`. -/
theorem blowUp_from_chernoff {θ p : ℝ} (hθ : 0 < θ) {n t : ℕ} (hn : 2 ≤ n)
    (ht : (t : ℝ) ≤ blowUpConst θ p * Real.log (n : ℝ)) :
    let k : ℝ := (blowUpDof θ p : ℝ)
    let s : ℝ := k / 4
    let R : ℝ := (n : ℝ) ^ θ
    (chiSqMomentConst (-s) k) ^ t * R ^ (-s) + (chiSqMomentConst s k) ^ t * R ^ (-s) ≤
      (n : ℝ) ^ (-p) := by
  intro k s R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hk4 : (4 : ℝ) ≤ k := by
    dsimp only [k, blowUpDof]; exact_mod_cast le_max_left 4 ⌈4 * (p + 2) / θ⌉₊
  have hk_pos : 0 < k := by linarith
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt : s < k / 2 := by dsimp only [s]; linarith
  have hθs : p + 2 ≤ θ * s := by
    have hceil : 4 * (p + 2) / θ ≤ k := by
      have h1 : 4 * (p + 2) / θ ≤ (⌈4 * (p + 2) / θ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 * (p + 2) / θ⌉₊ : ℝ) ≤ k := by
        dsimp only [k, blowUpDof]; exact_mod_cast le_max_right 4 ⌈4 * (p + 2) / θ⌉₊
      exact le_trans h1 h2
    have hmul := mul_le_mul_of_nonneg_left hceil hθ.le
    rw [mul_div_cancel₀ _ hθ.ne'] at hmul
    dsimp only [s]
    linarith
  set M : ℝ := max (chiSqMomentConst (-s) k) (max (chiSqMomentConst s k) (Real.exp 1))
  have hMe : Real.exp 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hMe
  have hlogM_ge : (1 : ℝ) ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hMe
  have hMt : M ^ t ≤ (n : ℝ) := by
    have htlog : (t : ℝ) * Real.log M ≤ Real.log (n : ℝ) := by
      have hc : blowUpConst θ p = 1 / Real.log M := rfl
      rw [hc] at ht
      have hmul := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ Real.log M)
      rw [mul_comm (1 / Real.log M), mul_assoc, one_div, inv_mul_cancel₀ (by linarith), mul_one]
        at hmul
      exact hmul
    calc M ^ t = Real.exp ((t : ℝ) * Real.log M) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hM_pos, mul_comm]
      _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr htlog
      _ = (n : ℝ) := Real.exp_log hn_pos
  have hC1_le : (chiSqMomentConst (-s) k) ^ t ≤ (n : ℝ) :=
    le_trans (pow_le_pow_left₀ (chiSqMomentConst_pos hk_pos (by linarith)).le
      (le_max_left _ _) t) hMt
  have hC2_le : (chiSqMomentConst s k) ^ t ≤ (n : ℝ) :=
    le_trans (pow_le_pow_left₀ (chiSqMomentConst_pos hk_pos (by linarith)).le
      (le_trans (le_max_left _ _) (le_max_right _ _)) t) hMt
  have hRs : R ^ (-s) ≤ (n : ℝ) ^ (-(p + 2)) := by
    dsimp only [R]
    rw [← Real.rpow_mul hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hcomb : (n : ℝ) * (n : ℝ) ^ (-(p + 2)) = (n : ℝ) ^ (-(p + 1)) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(p + 2))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p + 2)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + -(p + 2)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-(p + 1)) := by congr 1; ring
  have h2n : 2 * (n : ℝ) ^ (-(p + 1)) ≤ (n : ℝ) ^ (-p) := by
    calc 2 * (n : ℝ) ^ (-(p + 1))
        ≤ (n : ℝ) * (n : ℝ) ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right hn2 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p + 1)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + -(p + 1)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-p) := by congr 1; ring
  have hRs_nn : 0 ≤ R ^ (-s) := Real.rpow_nonneg (Real.rpow_nonneg hn_pos.le θ) (-s)
  calc (chiSqMomentConst (-s) k) ^ t * R ^ (-s) + (chiSqMomentConst s k) ^ t * R ^ (-s)
      ≤ (n : ℝ) * (n : ℝ) ^ (-(p + 2)) + (n : ℝ) * (n : ℝ) ^ (-(p + 2)) :=
        add_le_add (mul_le_mul hC1_le hRs hRs_nn hn_pos.le)
          (mul_le_mul hC2_le hRs hRs_nn hn_pos.le)
    _ = 2 * (n : ℝ) ^ (-(p + 1)) := by rw [hcomb]; ring
    _ ≤ (n : ℝ) ^ (-p) := h2n

/-- **Lemma `lem:chi-squared-blow-up` (`main.tex:518-524`)**:
For every `θ > 0` and polynomial exponent `p > 0`, choosing `k = blowUpDof θ p = O(p / θ)` and
`c = blowUpConst θ p > 0`, for all `n ≥ 2` and `t ≤ c log n`, a product of `t` i.i.d. `χ^2_k`
variables stays in `[n^(-θ), n^θ]` with probability at least `1 - n^(-p)`. -/
theorem chi_squared_prod_blow_up {θ p : ℝ} (hθ : 0 < θ) {n t : ℕ} (hn : 2 ≤ n)
    (ht : (t : ℝ) ≤ blowUpConst θ p * Real.log (n : ℝ)) :
    let k : ℝ := (blowUpDof θ p : ℝ)
    let μ := Measure.pi (fun _ : Fin t ↦ chiSquaredMeasure k)
    1 - (n : ℝ) ^ (-p) ≤
      μ.real {x : Fin t → ℝ | ((n : ℝ) ^ θ)⁻¹ ≤ ∏ i : Fin t, x i ∧
        ∏ i : Fin t, x i ≤ (n : ℝ) ^ θ} := by
  intro k μ
  have hk4 : (4 : ℝ) ≤ k := by
    dsimp only [k, blowUpDof]; exact_mod_cast le_max_left 4 ⌈4 * (p + 2) / θ⌉₊
  have hk_pos : 0 < k := by linarith
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set R : ℝ := (n : ℝ) ^ θ
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hn_pos θ
  have hch := chi_square_prod_chernoff (t := t) hk_pos hR_pos
  set s : ℝ := k / 4
  have hlo := hch.1 s (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
  have hhi := hch.2 s (by dsimp only [s]; linarith)
  have hsum := blowUp_from_chernoff hθ hn ht
  set good : Set (Fin t → ℝ) := {x | R⁻¹ ≤ ∏ i : Fin t, x i ∧ ∏ i : Fin t, x i ≤ R}
  set badLo : Set (Fin t → ℝ) := {x | ∏ i : Fin t, x i ≤ R⁻¹}
  set badHi : Set (Fin t → ℝ) := {x | R ≤ ∏ i : Fin t, x i}
  have hcompl : goodᶜ ⊆ badLo ∪ badHi := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, good] at hx
    rcases hx with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hprod_meas : Measurable (fun x : Fin t → ℝ ↦ ∏ i : Fin t, x i) :=
    Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
  have hgood_meas : MeasurableSet good :=
    (measurableSet_le measurable_const hprod_meas).inter
      (measurableSet_le hprod_meas measurable_const)
  have hbad_le : μ.real goodᶜ ≤ (n : ℝ) ^ (-p) := by
    calc μ.real goodᶜ ≤ μ.real (badLo ∪ badHi) := measureReal_mono hcompl
      _ ≤ μ.real badLo + μ.real badHi := measureReal_union_le _ _
      _ ≤ (chiSqMomentConst (-s) k) ^ t * R ^ (-s) + (chiSqMomentConst s k) ^ t * R ^ (-s) :=
          add_le_add hlo hhi
      _ ≤ (n : ℝ) ^ (-p) := hsum
  have hadd : μ.real good + μ.real goodᶜ = 1 := probReal_add_probReal_compl hgood_meas
  linarith

/-- Adaptive version of `lem:chi-squared-blow-up` for `alg:approx-quadratic`. -/
theorem adaptive_chi_squared_prod_blow_up {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ p : ℝ} (hθ : 0 < θ) {n t : ℕ} (hn : 2 ≤ n)
    (ht : (t : ℝ) ≤ blowUpConst θ p * Real.log (n : ℝ))
    (Y : Fin t → (Fin t → Ω) → ℝ)
    (hYmeas : ∀ j, Measurable (Y j))
    (hYadapt : ∀ (j : Fin t) (ω₁ ω₂ : Fin t → Ω),
      (∀ r : Fin t, r.val ≤ j.val → ω₁ r = ω₂ r) → Y j ω₁ = Y j ω₂)
    (hYlaw : ∀ (j : Fin t) (ω : Fin t → Ω),
      HasLaw (fun x : Ω ↦ Y j (Function.update ω j x))
        (chiSquaredMeasure (blowUpDof θ p : ℝ)) P) :
    let μ := Measure.pi (fun _ : Fin t ↦ P)
    1 - (n : ℝ) ^ (-p) ≤
      μ.real {ω | ((n : ℝ) ^ θ)⁻¹ ≤ ∏ j : Fin t, Y j ω ∧
        ∏ j : Fin t, Y j ω ≤ (n : ℝ) ^ θ} := by
  intro μ
  set k : ℝ := (blowUpDof θ p : ℝ)
  have hk4 : (4 : ℝ) ≤ k := by
    dsimp only [k, blowUpDof]; exact_mod_cast le_max_left 4 ⌈4 * (p + 2) / θ⌉₊
  have hk_pos : 0 < k := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set R : ℝ := (n : ℝ) ^ θ
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hn_pos θ
  have hch := adaptive_chi_square_prod_tail hk_pos hR_pos Y hYmeas hYadapt hYlaw
  set s : ℝ := k / 4
  have hlo := hch.1 s (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
  have hhi := hch.2 s (by dsimp only [s]; linarith)
  have hsum := blowUp_from_chernoff hθ hn ht
  set good : Set (Fin t → Ω) := {ω | R⁻¹ ≤ ∏ j : Fin t, Y j ω ∧ ∏ j : Fin t, Y j ω ≤ R}
  set badLo : Set (Fin t → Ω) := {ω | ∏ j : Fin t, Y j ω ≤ R⁻¹}
  set badHi : Set (Fin t → Ω) := {ω | R ≤ ∏ j : Fin t, Y j ω}
  have hcompl : goodᶜ ⊆ badLo ∪ badHi := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, good] at hω
    rcases hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hprod_meas : Measurable (fun ω : Fin t → Ω ↦ ∏ j : Fin t, Y j ω) :=
    Finset.measurable_prod _ fun j _ ↦ hYmeas j
  have hgood_meas : MeasurableSet good :=
    (measurableSet_le measurable_const hprod_meas).inter
      (measurableSet_le hprod_meas measurable_const)
  have hbad_le : μ.real goodᶜ ≤ (n : ℝ) ^ (-p) := by
    calc μ.real goodᶜ ≤ μ.real (badLo ∪ badHi) := measureReal_mono hcompl
      _ ≤ μ.real badLo + μ.real badHi := measureReal_union_le _ _
      _ ≤ (chiSqMomentConst (-s) k) ^ t * R ^ (-s) + (chiSqMomentConst s k) ^ t * R ^ (-s) :=
          add_le_add hlo hhi
      _ ≤ (n : ℝ) ^ (-p) := hsum
  have hadd : μ.real good + μ.real goodᶜ = 1 := probReal_add_probReal_compl hgood_meas
  linarith

/-! ### Gaussian Matrix Law and Johnson–Lindenstrauss (`thm:jl1984`, `main.tex:600-607`) -/

/-- Standard i.i.d. `N(0, 1)` Gaussian probability measure on `Matrix (Fin m) (Fin d) ℝ`. -/
noncomputable def gaussianMatMeasure (m d : ℕ) : Measure (Matrix (Fin m) (Fin d) ℝ) :=
  Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

/-- `gaussianMatMeasure m d` is a probability measure. -/
instance instIsProbabilityMeasureGaussianMat (m d : ℕ) :
    IsProbabilityMeasure (gaussianMatMeasure m d) := by
  unfold gaussianMatMeasure
  have : ∀ _ : Fin m, IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) :=
    fun _ ↦ Measure.pi.instIsProbabilityMeasure _
  exact Measure.pi.instIsProbabilityMeasure _

private theorem measurable_dotProduct_right {d : ℕ} (a : Fin d → ℝ) :
    Measurable (fun g : Fin d → ℝ ↦ g ⬝ᵥ a) :=
  Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const

private theorem measurable_sq_norm_mulVec {m d : ℕ} (a : Fin d → ℝ) :
    Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ (G *ᵥ a) ⬝ᵥ (G *ᵥ a)) := by
  have hrow : ∀ r : Fin m, Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ (G *ᵥ a) r) := fun r ↦
    (measurable_dotProduct_right a).comp (measurable_pi_apply r)
  exact Finset.measurable_sum _ fun r _ ↦ (hrow r).mul (hrow r)

/-- The square of a standard real Gaussian `N(0, 1)` has law `chiSquaredMeasure 1`. -/
private theorem gaussianReal_map_sq_eq :
    (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2) = chiSquaredMeasure 1 := by
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).mpr inferInstance
  have hmgf_sq : ∀ t : ℝ, t < 2⁻¹ →
      mgf id ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) t = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have hb : 0 < 1 - 2 * t := by linarith
    rw [mgf_id_map (by fun_prop), mgf, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    have hcomb : ∀ x : ℝ, Real.exp (-(x ^ 2) / 2) * Real.exp (t * x ^ 2) =
        Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := fun x ↦ by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : (fun x : ℝ ↦
        (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * Real.exp (t * x ^ 2)) =
        fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
      funext x; rw [mul_assoc, hcomb]
    rw [hrew, integral_const_mul, integral_gaussian]
    have hdiv : Real.pi / ((1 - 2 * t) / 2) = (2 * Real.pi) / (1 - 2 * t) := by field_simp
    rw [hdiv, Real.sqrt_div (by positivity), Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
    have hp : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    field_simp
  refine Measure.ext_of_charFun (TauCeti.charFun_eq_of_mgf_eq ?_ ?_).symm
  · rw [integrableExpSet_id_chiSquaredMeasure zero_lt_one, interior_Iio]
    norm_num
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹)] with t ht
    rw [mgf_id_chiSquaredMeasure zero_le_one ht, hmgf_sq t ht]

/-- The sum of squares of `m` i.i.d. `N(0, v)` variables has law
`(chiSquaredMeasure m).map (v * ·)`. -/
private theorem map_sum_sq_pi_gaussianReal_eq {m : ℕ} (v : ℝ≥0) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v).map (fun y : Fin m → ℝ ↦ ∑ r : Fin m, (y r) ^ 2) =
      (chiSquaredMeasure m).map ((v : ℝ) * ·) := by
  by_cases hv : v = 0
  · subst hv
    simp only [gaussianReal_zero_var, NNReal.coe_zero, zero_mul]
    have : IsProbabilityMeasure (chiSquaredMeasure m) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
    have hpi : (Measure.pi fun _ : Fin m ↦ Measure.dirac (0 : ℝ)) =
        Measure.dirac (0 : Fin m → ℝ) := by
      refine Measure.pi_eq (μ := fun _ : Fin m ↦ Measure.dirac (0 : ℝ)) fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      by_cases h0 : ∀ i : Fin m, (0 : ℝ) ∈ s i
      · simp [h0]
      · push Not at h0
        rcases h0 with ⟨i, hi⟩
        have hnot : (0 : Fin m → ℝ) ∉ Set.univ.pi s := fun hm ↦ hi (hm i (Set.mem_univ i))
        rw [Set.indicator_of_notMem hnot, Finset.prod_eq_zero (Finset.mem_univ i)]
        simp [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]
    have hsum_meas : Measurable (fun y : Fin m → ℝ ↦ ∑ r : Fin m, (y r) ^ 2) :=
      Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2
    rw [hpi, Measure.map_dirac' hsum_meas, Measure.map_const]
    simp
  · set P : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1
    have hindep : iIndepFun (fun (r : Fin m) (x : Fin m → ℝ) ↦ (x r) ^ 2) P := by
      have h1 : iIndepFun (fun (r : Fin m) (x : Fin m → ℝ) ↦ x r) P :=
        iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
      simpa [Function.comp_def] using h1.comp (fun _ (z : ℝ) ↦ z ^ 2) (fun _ ↦ by fun_prop)
    have hlaw : ∀ r : Fin m,
        HasLaw (fun x : Fin m → ℝ ↦ (x r) ^ 2) (chiSquaredMeasure 1) P := by
      intro r
      refine ⟨((measurable_pi_apply r).pow_const 2).aemeasurable, ?_⟩
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) r
      have hcomp : (fun x : Fin m → ℝ ↦ (x r) ^ 2) = (fun z : ℝ ↦ z ^ 2) ∘ (fun x ↦ x r) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ z ^ 2)
        (measurable_pi_apply r), hmp.map_eq, gaussianReal_map_sq_eq]
    have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hlaw
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hscale :
        (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ √(v : ℝ) * z) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1; ext; simp [Real.sq_sqrt v.coe_nonneg]
    have hpi_eq : (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) v) =
        P.map (fun x : Fin m → ℝ ↦ fun r ↦ √(v : ℝ) * x r) := by
      have hsf : ∀ _ : Fin m,
          SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ √(v : ℝ) * z)) :=
        fun _ ↦ by rw [hscale]; infer_instance
      have hm_scale : ∀ _ : Fin m,
          AEMeasurable (fun z : ℝ ↦ √(v : ℝ) * z) (gaussianReal (0 : ℝ) 1) :=
        fun _ ↦ (by fun_prop : Measurable fun z : ℝ ↦ √(v : ℝ) * z).aemeasurable
      rw [Measure.pi_map_pi hm_scale]
      simp_rw [hscale]
    have hsum_meas : Measurable (fun y : Fin m → ℝ ↦ ∑ r : Fin m, (y r) ^ 2) :=
      Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2
    have hmul_meas : Measurable (fun (x : Fin m → ℝ) (r : Fin m) ↦ √(v : ℝ) * x r) :=
      Measurable.of_eval fun r ↦ measurable_const.mul (measurable_pi_apply r)
    rw [hpi_eq, Measure.map_map hsum_meas hmul_meas]
    have hcomp : ((fun y : Fin m → ℝ ↦ ∑ r : Fin m, (y r) ^ 2) ∘
        fun (x : Fin m → ℝ) (r : Fin m) ↦ √(v : ℝ) * x r) =
        ((v : ℝ) * ·) ∘ (fun x : Fin m → ℝ ↦ ∑ r : Fin m, (x r) ^ 2) := by
      funext x
      simp only [Function.comp_apply, mul_pow, Real.sq_sqrt v.coe_nonneg, ← Finset.mul_sum]
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ (v : ℝ) * x) hsum_meas,
      hsum.map_eq]

/-- A linear functional `g ↦ g ⬝ᵥ a` of i.i.d. standard Gaussians has law `N(0, ‖a‖_2^2)`. -/
theorem hasLaw_dotProduct_pi_gaussianReal {d : ℕ} (a : Fin d → ℝ) :
    HasLaw (fun g : Fin d → ℝ ↦ g ⬝ᵥ a)
      (gaussianReal 0 (Real.toNNReal (a ⬝ᵥ a)))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  classical
  set P : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun (j : Fin d) (g : Fin d → ℝ) ↦ g j * a j) P := by
    have h1 : iIndepFun (fun (j : Fin d) (g : Fin d → ℝ) ↦ g j) P :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa [Function.comp_def] using
      h1.comp (fun j (x : ℝ) ↦ x * a j) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : Fin d,
      HasLaw (fun g : Fin d → ℝ ↦ g j * a j)
        (gaussianReal 0 (Real.toNNReal ((a j) ^ 2))) P := by
    intro j
    refine ⟨((measurable_pi_apply j).mul measurable_const).aemeasurable, ?_⟩
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) j
    have hcomp : (fun g : Fin d → ℝ ↦ g j * a j) = (fun x : ℝ ↦ a j * x) ∘ (fun g ↦ g j) := by
      funext g; simp [mul_comm]
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ a j * x)
      (measurable_pi_apply j), hmp.map_eq, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [sq, Real.coe_toNNReal _ (mul_self_nonneg _)]
  have hsum : ∀ s : Finset (Fin d),
      HasLaw (∑ j ∈ s, fun g : Fin d → ℝ ↦ g j * a j)
        (gaussianReal 0 (Real.toNNReal (∑ j ∈ s, (a j) ^ 2))) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert j s hj ih =>
      have hadd := (hindep.indepFun_finsetSum_of_notMem₀
        (fun i ↦ (hlaw i).aemeasurable) hj).symm.hasLaw_add (hlaw j) ih
      rw [gaussianReal_conv_gaussianReal, zero_add] at hadd
      have hvar : Real.toNNReal ((a j) ^ 2) + Real.toNNReal (∑ i ∈ s, (a i) ^ 2) =
          Real.toNNReal (∑ i ∈ insert j s, (a i) ^ 2) := by
        rw [← Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Finset.sum_insert hj]
      rw [hvar] at hadd
      simpa [Finset.sum_insert hj] using hadd
  have heq : (fun g : Fin d → ℝ ↦ g ⬝ᵥ a) = ∑ j ∈ Finset.univ, fun g : Fin d → ℝ ↦ g j * a j := by
    funext g; simp [dotProduct]
  have hvar_eq : Real.toNNReal (a ⬝ᵥ a) = Real.toNNReal (∑ j ∈ Finset.univ, (a j) ^ 2) := by
    congr 1; simp [dotProduct, sq]
  rw [heq, hvar_eq]
  exact hsum Finset.univ

/-- For any fixed `a : Fin d → ℝ`, under `G ~ gaussianMatMeasure m d`, the squared Euclidean norm
`‖G a‖_2^2 = (G *ᵥ a) ⬝ᵥ (G *ᵥ a)` has law `(chiSquaredMeasure m).map ((a ⬝ᵥ a) * ·)`. -/
theorem hasLaw_sq_norm_gaussianMat_mulVec {m d : ℕ} (a : Fin d → ℝ) :
    HasLaw (fun G : Matrix (Fin m) (Fin d) ℝ ↦ (G *ᵥ a) ⬝ᵥ (G *ᵥ a))
      ((chiSquaredMeasure m).map ((a ⬝ᵥ a) * ·)) (gaussianMatMeasure m d) := by
  refine ⟨(measurable_sq_norm_mulVec a).aemeasurable, ?_⟩
  let v : ℝ≥0 := Real.toNNReal (a ⬝ᵥ a)
  have hv_coe : (v : ℝ) = a ⬝ᵥ a :=
    Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (a j))
  have hrow : (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1).map (fun g ↦ g ⬝ᵥ a) =
      gaussianReal 0 v := (hasLaw_dotProduct_pi_gaussianReal a).map_eq
  have hmap_pi : (gaussianMatMeasure m d).map (fun G : Matrix (Fin m) (Fin d) ℝ ↦ G *ᵥ a) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 v := by
    change Measure.map (fun (G : Fin m → Fin d → ℝ) r ↦ G r ⬝ᵥ a)
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 v
    have hsf : ∀ _ : Fin m,
        SigmaFinite ((Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1).map (fun g ↦ g ⬝ᵥ a)) :=
      fun _ ↦ by rw [hrow]; infer_instance
    rw [Measure.pi_map_pi fun _ ↦ (measurable_dotProduct_right a).aemeasurable]
    simp_rw [hrow]
  have hcomp : (fun G : Matrix (Fin m) (Fin d) ℝ ↦ (G *ᵥ a) ⬝ᵥ (G *ᵥ a)) =
      (fun y : Fin m → ℝ ↦ ∑ r : Fin m, (y r) ^ 2) ∘ (fun G ↦ G *ᵥ a) := by
    funext G; simp [dotProduct, sq]
  have hsum_meas : Measurable (fun y : Fin m → ℝ ↦ ∑ r : Fin m, (y r) ^ 2) :=
    Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2
  have hmv_meas : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ G *ᵥ a) :=
    Measurable.of_eval fun r ↦ (measurable_dotProduct_right a).comp (measurable_pi_apply r)
  rw [hcomp, ← Measure.map_map hsum_meas hmv_meas, hmap_pi,
    map_sum_sq_pi_gaussianReal_eq v, hv_coe]

/-- Normalized form for nonzero `a`: `‖G a‖_2^2 / ‖a‖_2^2` has exact law `chiSquaredMeasure m`. -/
theorem hasLaw_sq_norm_div_gaussianMat_mulVec {m d : ℕ} {a : Fin d → ℝ} (ha : a ⬝ᵥ a ≠ 0) :
    HasLaw (fun G : Matrix (Fin m) (Fin d) ℝ ↦ ((G *ᵥ a) ⬝ᵥ (G *ᵥ a)) / (a ⬝ᵥ a))
      (chiSquaredMeasure m) (gaussianMatMeasure m d) := by
  refine ⟨((measurable_sq_norm_mulVec a).div_const (a ⬝ᵥ a)).aemeasurable, ?_⟩
  have h1 := (hasLaw_sq_norm_gaussianMat_mulVec (m := m) a).map_eq
  have hcomp : (fun G : Matrix (Fin m) (Fin d) ℝ ↦ ((G *ᵥ a) ⬝ᵥ (G *ᵥ a)) / (a ⬝ᵥ a)) =
      (fun x : ℝ ↦ x / (a ⬝ᵥ a)) ∘ (fun G ↦ (G *ᵥ a) ⬝ᵥ (G *ᵥ a)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x / (a ⬝ᵥ a))
      (measurable_sq_norm_mulVec a), h1,
    Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x / (a ⬝ᵥ a))
      (by fun_prop : Measurable fun x : ℝ ↦ (a ⬝ᵥ a) * x)]
  have hid : (fun x : ℝ ↦ x / (a ⬝ᵥ a)) ∘ ((a ⬝ᵥ a) * ·) = id := by
    funext x; simp [mul_div_cancel_left₀ _ ha]
  rw [hid, Measure.map_id]

/-- Elementary log bound: `log (1 + ε) - ε ≤ -ε^2 / 4` for all `ε ∈ [0, 1]`. -/
private theorem log_one_add_sub_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Real.log (1 + ε) - ε ≤ -(ε ^ 2 / 4) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 4
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) ε,
      HasDerivAt f (x * (x - 1) / (2 * (1 + x))) x := by
    intro x hx
    have hpos : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have ha : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log hpos
    have hb : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) ((2 * x ^ (2 - 1)) / 4) x :=
      (hasDerivAt_pow 2 x).div_const 4
    convert (ha.sub hb).add hc using 1
    field_simp [hpos]
    ring
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) ε) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 ε)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]
        have hx0 : 0 < x := hx.1
        have hx1 : x ≤ 1 := le_trans hx.2.le h1
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx0.le (by linarith))
          (by linarith))
  have hle : f ε ≤ f 0 := hanti (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
  simp only [f, add_zero, Real.log_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hle
  linarith

/-- Elementary log bound: `log (1 - ε) + ε ≤ -ε^2 / 2` for all `ε ∈ [0, 1)`. -/
private theorem log_one_sub_add_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Real.log (1 - ε) + ε ≤ -(ε ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) ε,
      HasDerivAt g (-(x ^ 2) / (1 - x)) x := by
    intro x hx
    have hpos : (1 - x : ℝ) ≠ 0 := by linarith [hx.2, h1]
    have ha : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact hsub.log hpos
    have hb : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    convert (ha.add hb).add hc using 1
    field_simp [hpos]
    ring
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) ε) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 ε)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]
        have hx1 : 0 < 1 - x := by linarith [hx.2, h1]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hx1.le)
  have hle : g ε ≤ g 0 := hanti (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
  simp only [g, sub_zero, Real.log_one, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hle
  linarith

/-- Two-sided sub-exponential concentration for a single `χ^2_m` variable (`m ≥ 1`, `ε ∈ (0, 1)`):
`Pr[|X / m - 1| > ε] ≤ 2 * exp (-m * ε^2 / 8)`. -/
theorem chiSquaredMeasure_two_sided_tail {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    let μ := chiSquaredMeasure (m : ℝ)
    μ.real {x : ℝ | x < (1 - ε) * (m : ℝ) ∨ (1 + ε) * (m : ℝ) < x} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
  intro μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure hm_pos.le
  -- Upper tail via MGF at `t = ε / (2 * (1 + ε)) < 1 / 2`.
  have hhi : μ.real {x : ℝ | (1 + ε) * (m : ℝ) ≤ x} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    set t : ℝ := ε / (2 * (1 + ε))
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < 2⁻¹ := by
      dsimp only [t]; rw [div_lt_iff₀ (by positivity)]; linarith
    have h12t : 1 - 2 * t = (1 + ε)⁻¹ := by
      dsimp only [t]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
    have hmgf_int : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
      have hmem : t ∈ integrableExpSet id μ := by
        rw [integrableExpSet_id_chiSquaredMeasure hm_pos]; exact Set.mem_Iio.mpr (by linarith)
      simpa [integrableExpSet] using hmem
    have hmgf_eq : ∫ x : ℝ, Real.exp (t * x) ∂μ = (1 + ε) ^ ((m : ℝ) / 2) := by
      have h := mgf_id_chiSquaredMeasure hm_pos.le ht_lt
      simp only [mgf, id_eq] at h
      rw [h, h12t, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv]
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      ((by fun_prop : Measurable fun x : ℝ ↦
        ENNReal.ofReal (Real.exp (t * x))).aemeasurable)
      (ENNReal.ofReal (Real.exp (t * ((1 + ε) * (m : ℝ)))))
    have hset : {x : ℝ | (1 + ε) * (m : ℝ) ≤ x} ⊆
        {x : ℝ | ENNReal.ofReal (Real.exp (t * ((1 + ε) * (m : ℝ)))) ≤
          ENNReal.ofReal (Real.exp (t * x))} := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht_pos.le))
    have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x)) ∂μ =
        ENNReal.ofReal ((1 + ε) ^ ((m : ℝ) / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hmgf_int
        (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le), hmgf_eq]
    have hle_enn : ENNReal.ofReal (Real.exp (t * ((1 + ε) * (m : ℝ)))) *
        μ {x : ℝ | (1 + ε) * (m : ℝ) ≤ x} ≤ ENNReal.ofReal ((1 + ε) ^ ((m : ℝ) / 2)) :=
      le_trans (mul_le_mul_right (measure_mono hset) _) (hmarkov.trans hlint.le)
    have hreal : Real.exp (t * ((1 + ε) * (m : ℝ))) * μ.real {x : ℝ | (1 + ε) * (m : ℝ) ≤ x} ≤
        (1 + ε) ^ ((m : ℝ) / 2) := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)] at hto
      exact hto
    have htm : t * ((1 + ε) * (m : ℝ)) = ε * (m : ℝ) / 2 := by
      dsimp only [t]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
    have hbound : (1 + ε) ^ ((m : ℝ) / 2) / Real.exp (t * ((1 + ε) * (m : ℝ))) ≤
        Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
      rw [htm, Real.rpow_def_of_pos (by linarith), ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have hlog := log_one_add_sub_le hε0.le hε1.le
      nlinarith
    exact le_trans ((le_div_iff₀' (Real.exp_pos _)).mpr hreal) hbound
  -- Lower tail via MGF at `t = -ε / (2 * (1 - ε)) < 0 < 1 / 2`.
  have hlo : μ.real {x : ℝ | x ≤ (1 - ε) * (m : ℝ)} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    set t : ℝ := -ε / (2 * (1 - ε))
    have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have ht_lt : t < 2⁻¹ := lt_trans ht_neg (by norm_num)
    have h12t : 1 - 2 * t = (1 - ε)⁻¹ := by
      dsimp only [t]; field_simp [show (1 - ε : ℝ) ≠ 0 by linarith]; ring
    have hmgf_int : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
      have hmem : t ∈ integrableExpSet id μ := by
        rw [integrableExpSet_id_chiSquaredMeasure hm_pos]; exact Set.mem_Iio.mpr (by linarith)
      simpa [integrableExpSet] using hmem
    have hmgf_eq : ∫ x : ℝ, Real.exp (t * x) ∂μ = (1 - ε) ^ ((m : ℝ) / 2) := by
      have h := mgf_id_chiSquaredMeasure hm_pos.le ht_lt
      simp only [mgf, id_eq] at h
      rw [h, h12t, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv]
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      ((by fun_prop : Measurable fun x : ℝ ↦
        ENNReal.ofReal (Real.exp (t * x))).aemeasurable)
      (ENNReal.ofReal (Real.exp (t * ((1 - ε) * (m : ℝ)))))
    have hset : {x : ℝ | x ≤ (1 - ε) * (m : ℝ)} ⊆
        {x : ℝ | ENNReal.ofReal (Real.exp (t * ((1 - ε) * (m : ℝ)))) ≤
          ENNReal.ofReal (Real.exp (t * x))} := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx ht_neg.le))
    have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x)) ∂μ =
        ENNReal.ofReal ((1 - ε) ^ ((m : ℝ) / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hmgf_int
        (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le), hmgf_eq]
    have hle_enn : ENNReal.ofReal (Real.exp (t * ((1 - ε) * (m : ℝ)))) *
        μ {x : ℝ | x ≤ (1 - ε) * (m : ℝ)} ≤ ENNReal.ofReal ((1 - ε) ^ ((m : ℝ) / 2)) :=
      le_trans (mul_le_mul_right (measure_mono hset) _) (hmarkov.trans hlint.le)
    have hreal : Real.exp (t * ((1 - ε) * (m : ℝ))) * μ.real {x : ℝ | x ≤ (1 - ε) * (m : ℝ)} ≤
        (1 - ε) ^ ((m : ℝ) / 2) := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)] at hto
      exact hto
    have htm : t * ((1 - ε) * (m : ℝ)) = -(ε * (m : ℝ) / 2) := by
      dsimp only [t]; field_simp [show (1 - ε : ℝ) ≠ 0 by linarith]
    have hbound : (1 - ε) ^ ((m : ℝ) / 2) / Real.exp (t * ((1 - ε) * (m : ℝ))) ≤
        Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
      rw [htm, Real.rpow_def_of_pos (by linarith), ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have hlog := log_one_sub_add_le hε0.le hε1
      nlinarith
    exact le_trans ((le_div_iff₀' (Real.exp_pos _)).mpr hreal) hbound
  have hsub : {x : ℝ | x < (1 - ε) * (m : ℝ) ∨ (1 + ε) * (m : ℝ) < x} ⊆
      {x : ℝ | x ≤ (1 - ε) * (m : ℝ)} ∪ {x : ℝ | (1 + ε) * (m : ℝ) ≤ x} := by
    rintro x (h | h)
    · exact Or.inl h.le
    · exact Or.inr h.le
  calc μ.real {x : ℝ | x < (1 - ε) * (m : ℝ) ∨ (1 + ε) * (m : ℝ) < x}
      ≤ μ.real ({x : ℝ | x ≤ (1 - ε) * (m : ℝ)} ∪ {x : ℝ | (1 + ε) * (m : ℝ) ≤ x}) :=
        measureReal_mono hsub
    _ ≤ μ.real {x : ℝ | x ≤ (1 - ε) * (m : ℝ)} + μ.real {x : ℝ | (1 + ε) * (m : ℝ) ≤ x} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 8) + Real.exp (-(m : ℝ) * ε ^ 2 / 8) := add_le_add hlo hhi
    _ = 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by ring

/-- **Theorem `thm:jl1984` (`main.tex:600-607`) — Gaussian Johnson–Lindenstrauss Lemma**:
For any `n ≥ 1`, `d : ℕ`, `ε ∈ (0, 1)`, `δ ∈ (0, 1)`, and `m ≥ 8 * ε^(-2) * log (2 * n / δ)`
(`m ≥ 1`), for any `n` points `a : Fin n → Fin d → ℝ`, a random standard Gaussian matrix
`G : Matrix (Fin m) (Fin d) ℝ` satisfies
`(1 - ε) ‖a_i‖_2^2 ≤ (1 / m) ‖G a_i‖_2^2 ≤ (1 + ε) ‖a_i‖_2^2`
simultaneously for all `i : Fin n` with probability at least `1 - δ`. -/
theorem gaussian_johnson_lindenstrauss {n d m : ℕ} (hm : 1 ≤ m) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hm_ge : 8 * ε ^ (-2 : ℤ) * Real.log (2 * (n : ℝ) / δ) ≤ (m : ℝ))
    (a : Fin n → Fin d → ℝ) :
    1 - δ ≤ (gaussianMatMeasure m d).real {G : Matrix (Fin m) (Fin d) ℝ |
      ∀ i : Fin n, IsApproxScalar ε (((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (m : ℝ)) (a i ⬝ᵥ a i)} := by
  set μ := gaussianMatMeasure m d
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set good : Set (Matrix (Fin m) (Fin d) ℝ) :=
    {G | ∀ i : Fin n, IsApproxScalar ε (((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (m : ℝ)) (a i ⬝ᵥ a i)}
  have hgood_meas : MeasurableSet good := by
    have hset : good = ⋂ i : Fin n,
        ({G : Matrix (Fin m) (Fin d) ℝ |
            (1 - ε) * (a i ⬝ᵥ a i) ≤ ((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (m : ℝ)} ∩
          {G : Matrix (Fin m) (Fin d) ℝ |
            ((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (m : ℝ) ≤ (1 + ε) * (a i ⬝ᵥ a i)}) := by
      ext G; simp [good, isApproxScalar_iff]
    rw [hset]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm_i : Measurable (fun G : Matrix (Fin m) (Fin d) ℝ ↦
        ((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (m : ℝ)) :=
      (measurable_sq_norm_mulVec (a i)).div_const (m : ℝ)
    exact (measurableSet_le measurable_const hm_i).inter
      (measurableSet_le hm_i measurable_const)
  by_cases hn0 : n = 0
  · subst hn0
    have hgood_univ : good = Set.univ := by ext G; simp [good]
    rw [hgood_univ, probReal_univ]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  -- Per-vector failure probability bound `≤ 2 * exp (-m * ε^2 / 8)`.
  let bad : Fin n → Set (Matrix (Fin m) (Fin d) ℝ) := fun i ↦
    {G | ¬ IsApproxScalar ε (((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (m : ℝ)) (a i ⬝ᵥ a i)}
  have hbad_i : ∀ i : Fin n, μ.real (bad i) ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    intro i
    by_cases ha0 : a i ⬝ᵥ a i = 0
    · have hai : a i = 0 := by
        ext j
        have hsum : ∑ k : Fin d, (a i k) ^ 2 = 0 := by simpa [dotProduct, sq] using ha0
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum j
          (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq
      have hemp : bad i = ∅ := by
        ext G; simp [bad, hai, isApproxScalar_iff]
      rw [hemp, measureReal_empty]
      positivity
    · have ha_pos : 0 < a i ⬝ᵥ a i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) (Ne.symm ha0)
      have hlaw := hasLaw_sq_norm_div_gaussianMat_mulVec (m := m) ha0
      set S : Set ℝ := {x : ℝ | x < (1 - ε) * (m : ℝ) ∨ (1 + ε) * (m : ℝ) < x}
      have hpre : bad i = (fun G : Matrix (Fin m) (Fin d) ℝ ↦
          ((G *ᵥ a i) ⬝ᵥ (G *ᵥ a i)) / (a i ⬝ᵥ a i)) ⁻¹' S := by
        ext G
        simp only [bad, S, Set.mem_ofPred_eq, Set.mem_preimage, isApproxScalar_iff, not_and_or,
          not_le]
        constructor <;> rintro (h | h)
        · left
          have h' : (G *ᵥ a i) ⬝ᵥ (G *ᵥ a i) < (1 - ε) * (a i ⬝ᵥ a i) * (m : ℝ) :=
            (div_lt_iff₀ hm_pos).mp h
          exact (div_lt_iff₀ ha_pos).mpr (by linarith)
        · right
          have h' : (1 + ε) * (a i ⬝ᵥ a i) * (m : ℝ) < (G *ᵥ a i) ⬝ᵥ (G *ᵥ a i) :=
            (lt_div_iff₀ hm_pos).mp h
          exact (lt_div_iff₀ ha_pos).mpr (by linarith)
        · left
          have h' : (G *ᵥ a i) ⬝ᵥ (G *ᵥ a i) < (1 - ε) * (m : ℝ) * (a i ⬝ᵥ a i) :=
            (div_lt_iff₀ ha_pos).mp h
          exact (div_lt_iff₀ hm_pos).mpr (by linarith)
        · right
          have h' : (1 + ε) * (m : ℝ) * (a i ⬝ᵥ a i) < (G *ᵥ a i) ⬝ᵥ (G *ᵥ a i) :=
            (lt_div_iff₀ ha_pos).mp h
          exact (lt_div_iff₀ hm_pos).mpr (by linarith)
      have hS_meas : MeasurableSet S :=
        (measurableSet_lt measurable_id measurable_const).union
          (measurableSet_lt measurable_const measurable_id)
      rw [hpre, Measure.real,
        ← Measure.map_apply ((measurable_sq_norm_mulVec (a i)).div_const _) hS_meas, hlaw.map_eq]
      exact chiSquaredMeasure_two_sided_tail hm hε0 hε1
  have hcompl : goodᶜ ⊆ ⋃ i : Fin n, bad i := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, good] at hG
    rcases hG with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hunion : μ.real goodᶜ ≤ (n : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) := by
    calc μ.real goodᶜ
        ≤ μ.real (⋃ i : Fin n, bad i) := measureReal_mono hcompl
      _ = μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), bad i) := by simp
      _ ≤ ∑ i : Fin n, μ.real (bad i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i : Fin n, (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) :=
          Finset.sum_le_sum fun i _ ↦ hbad_i i
      _ = (n : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) := by simp
  have hexp_le : (n : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) ≤ δ := by
    have hlog_le : Real.log (2 * (n : ℝ) / δ) ≤ (m : ℝ) * ε ^ 2 / 8 := by
      have hε2 : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by
        rw [_root_.zpow_neg, zpow_ofNat]
      rw [hε2] at hm_ge
      have hmul := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg ε)
      have hsimp : 8 * (ε ^ 2)⁻¹ * Real.log (2 * (n : ℝ) / δ) * ε ^ 2 =
          8 * Real.log (2 * (n : ℝ) / δ) := by
        field_simp [hε0.ne']
      linarith
    have h1 : Real.exp (-(m : ℝ) * ε ^ 2 / 8) ≤ δ / (2 * (n : ℝ)) := by
      have hneg : -(m : ℝ) * ε ^ 2 / 8 ≤ -Real.log (2 * (n : ℝ) / δ) := by linarith
      calc Real.exp (-(m : ℝ) * ε ^ 2 / 8)
          ≤ Real.exp (-Real.log (2 * (n : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
        _ = (2 * (n : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (2 * (n : ℝ)) := inv_div _ _
    have h2 : (n : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) ≤
        (n : ℝ) * (2 * (δ / (2 * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hn_pos.le
    have h3 : (n : ℝ) * (2 * (δ / (2 * (n : ℝ)))) = δ := by field_simp [hn_pos.ne']
    linarith
  have hadd : μ.real good + μ.real goodᶜ = 1 := probReal_add_probReal_compl hgood_meas
  linarith [hunion, hexp_le]

end Papers.arxiv_2501_01801
