module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Habib, Remi Chou, Taejoon Kim,
   "Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise",
   arXiv:2508.15523 (v1), https://arxiv.org/abs/2508.15523. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15523.Defs
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.LogNormal.Basic

import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Noisy-Input Privacy Analysis and Refutation of Proposition 4 (`arXiv:2508.15523v1`)

This module formalizes Section V and Appendix F of Habib, Chou, and Kim, *Stabilization of Perturbed
Loss Function: Differential Privacy without Gradient Noise*, `arXiv:2508.15523v1`, using
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

1. **Appendix F.I (`app:senn_fm`)**: sensitivity-difference algebra and monotonicity
   `spof_noisy_diff_eq`, `spof_noisy_diff_le`, `prob_mono_of_ae_le`, and `probReal_mono_of_ae_le`.
2. **Appendix F.II sound derivations (`app:comb`)**: the i.i.d. Gaussian environmental noise
   measure `gaussianNoiseMeasure`, linear-combination law
   `hasLaw_dotProduct_gaussianNoiseMeasure`, the canonical log-normal density
   `TauCeti.Probability.logNormalPDFReal` / `TauCeti.Probability.logNormalPDF` with
   `logNormalPDFReal_eq_paper_formula`, `hasPDF_exp_gaussianReal`, and the change-of-variables
   identity, the corrected algebraic inverse `noisyHiddenScaleInv` and derivative, and the
   max-order-statistics CDF identity `prob_scaledMax_lt_one_eq`.
3. **Case-2 disproof of Proposition 4 (`prop:prob`, `main.tex:414, 418-421`)**: strict upper
   bounds `< 1 / 2` for `Pr[b_j < 1]`, `Pr[b_max < 1]`, `Pr[hatDelta^[N] < hatDelta]`, and
   the i.i.d. `b_j` model, together with explicit negations and `standing_hypotheses_nonvacuous`.

## Main declarations

- `Papers.arxiv_2508_15523.spof_noisy_diff_le`,
  `Papers.arxiv_2508_15523.prob_mono_of_ae_le`,
  `Papers.arxiv_2508_15523.probReal_mono_of_ae_le`.
- `Papers.arxiv_2508_15523.gaussianNoiseMeasure`,
  `Papers.arxiv_2508_15523.hasLaw_dotProduct_gaussianNoiseMeasure`,
  `Papers.arxiv_2508_15523.logNormalPDFReal_eq_paper_formula`,
  `Papers.arxiv_2508_15523.hasPDF_exp_gaussianReal`,
  `Papers.arxiv_2508_15523.noisyHiddenScaleInv`,
  `Papers.arxiv_2508_15523.prob_scaledMax_lt_one_eq`.
- `Papers.arxiv_2508_15523.disproof_prop_prob_b_j_lt_one`,
  `Papers.arxiv_2508_15523.disproof_prop_prob_b_max_lt_one`,
  `Papers.arxiv_2508_15523.disproof_prop_prob_hatDelta_lt`,
  `Papers.arxiv_2508_15523.disproof_prop_prob_iid_b_j_lt_one`,
  `Papers.arxiv_2508_15523.standing_hypotheses_nonvacuous`.

## Source correspondence

- `main.tex:869-891`:
  `spof_noisy_diff_eq`, `spof_noisy_diff_le`, `prob_mono_of_ae_le`, `probReal_mono_of_ae_le`.
- `main.tex:909-987`: `gaussianNoiseMeasure`, `hasLaw_dotProduct_gaussianNoiseMeasure`,
  `logNormalPDFReal_eq_paper_formula`, `logNormalPDF_mul_exp_eq_gaussianPDFReal`,
  `hasPDF_exp_gaussianReal`, `pdf_exp_gaussianReal_ae_eq`, `noisyHiddenScaleInv`,
  `noisyHiddenScaleInv_left_inv`, `noisyHiddenScaleInv_right_inv`,
  `hasDerivAt_noisyHiddenScaleInv`, `prob_scaledMax_lt_one_eq`.
- `main.tex:414, 418-421`: `disproof_prop_prob_b_j_lt_one`,
  `disproof_prop_prob_b_max_lt_one`, `disproof_prop_prob_hatDelta_lt`,
  `disproof_prop_prob_iid_b_j_lt_one`, `not_exists_large_sigma_prop_prob`,
  `not_prop_prob_b_max_ge_half`, `standing_hypotheses_nonvacuous`.

## Formalization Notes

- **Irreparably false key claim (Proposition 4, `prop:prob`, `main.tex:414, 418-421`)**:
  `Pr[b_max < 1] >= 0.5`, `Pr[b_j < 1] >= 0.5`, and `Pr[hatDelta^[N] < hatDelta] >= 0.5` fail
  for all `l >= 2`, `sigma > 0`, encoder weights `W_j`, and inputs `x_j` (and for `b_max`
  whenever `v > 0` and `2 <= l` or `2 <= N`).
- **Missing norm square (`main.tex:921, 932`)**:
  `Var(W_{j(i:)}^T n_j) = sigma^2 ||W_{j(i:)}||_2^2`, not `sigma^2 ||W_{j(i:)}||_2`
  (`erratum_dotProduct_variance_norm_false`).
- **Algebraic inverse & derivative (`main.tex:954, 959, 976`)**: `X(y) = y / (1 + h(y - 1))`
  inverts to `y = x(1 - h) / (1 - hx)`, not `x / (1 - hx + h)` (`erratum_inverse_formula_false`,
  `erratum_inverse_deriv_false`).
-/

public section

namespace Papers.arxiv_2508_15523

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

/-! ### 1. Appendix F.I: Sensitivity Difference and Event Monotonicity -/

section AppendixFI

/-- Exact algebraic simplification of the `i`-th noiseless-vs-noisy SPOF sensitivity difference
for `0 ≤ b_j` and `0 ≤ x ≤ 1` (`main.tex:873-879`). -/
theorem spof_noisy_diff_eq {bj x : ℝ} (hbj : 0 ≤ bj) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * (|-bj * x| / 2 + |bj * x| / 4 + |bj * (1 - x)| / 2 + |bj * (x - 1)| / 4) -
      2 * (|-x| / 2 + |x| / 4 + |1 - x| / 2 + |x - 1| / 4) =
      3 * (bj - 1) / 2 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hx1_nonpos : x - 1 ≤ 0 := sub_nonpos.mpr hx1
  have hbx : 0 ≤ bj * x := mul_nonneg hbj hx0
  have hb1x : 0 ≤ bj * (1 - x) := mul_nonneg hbj h1x
  have hbx1 : bj * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbj hx1_nonpos
  rw [abs_of_nonpos (by linarith), abs_of_nonneg hbx, abs_of_nonneg hb1x, abs_of_nonpos hbx1,
    abs_of_nonpos (by linarith), abs_of_nonneg hx0, abs_of_nonneg h1x, abs_of_nonpos hx1_nonpos]
  ring

/-- Equality `3 / 2 * bj - 3 / 2 = 3 * (bj - 1) / 2` and monotonicity whenever `bj ≤ bmax`
(`main.tex:878-880`). -/
theorem spof_noisy_diff_le {bj bmax : ℝ} (h : bj ≤ bmax) :
    3 / 2 * bj - 3 / 2 = 3 * (bj - 1) / 2 ∧ 3 * (bj - 1) / 2 ≤ 3 * (bmax - 1) / 2 := by
  constructor <;> linarith

/-- Monotonicity of sub-unit probability from `b_j ≤ b_max` almost everywhere (`main.tex:884`). -/
theorem prob_mono_of_ae_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {bj bmax : Ω → ℝ} (hle : ∀ᵐ ω ∂μ, bj ω ≤ bmax ω) :
    μ {ω | bmax ω < 1} ≤ μ {ω | bj ω < 1} := by
  refine measure_mono_ae ?_
  filter_upwards [hle] with ω hω hlt
  exact lt_of_le_of_lt hω hlt

/-- Finite-measure `.real` version of `prob_mono_of_ae_le`. -/
theorem probReal_mono_of_ae_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {bj bmax : Ω → ℝ} (hle : ∀ᵐ ω ∂μ, bj ω ≤ bmax ω) :
    μ.real {ω | bmax ω < 1} ≤ μ.real {ω | bj ω < 1} :=
  ENNReal.toReal_mono (measure_ne_top μ _) (prob_mono_of_ae_le μ hle)

end AppendixFI

/-! ### 2. Appendix F.II: Sound Derivations, Inverse Formula, and Max Order Statistics -/

section AppendixFII

/-- Standing i.i.d. Gaussian environmental noise distribution `N(0, sigma^2)^n` on `Fin n -> R`
(`main.tex:397, 909`). -/
noncomputable def gaussianNoiseMeasure (n : ℕ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))

/-- Unfolding formula for `gaussianNoiseMeasure`. -/
lemma gaussianNoiseMeasure_def (n : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure n σ =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

/-- `gaussianNoiseMeasure n sigma` is a probability measure. -/
instance isProbabilityMeasure_gaussianNoiseMeasure (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure n σ) := by
  rw [gaussianNoiseMeasure_def]
  infer_instance

/-- When `sigma != 0`, `gaussianNoiseMeasure n sigma` assigns positive measure to every nonempty
open set in `Fin n -> R`. -/
private lemma isOpenPosMeasure_gaussianNoiseMeasure (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    Measure.IsOpenPosMeasure (gaussianNoiseMeasure n σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    intro hv0
    apply hσ
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal hv0
    exact sq_eq_zero_iff.mp hsq
  have : Measure.IsOpenPosMeasure (gaussianReal 0 v) :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  refine ⟨fun S hS hSne ↦ ?_⟩
  rcases hSne with ⟨x₀, hx₀⟩
  rcases isOpen_pi_iff'.mp hS x₀ hx₀ with ⟨u, hu, huS⟩
  have hpos : ∀ k : Fin n, 0 < gaussianReal 0 v (u k) :=
    fun k ↦ (hu k).1.measure_pos (gaussianReal 0 v) ⟨x₀ k, (hu k).2⟩
  have hprod_ne : (gaussianNoiseMeasure n σ) (Set.univ.pi u) ≠ 0 := by
    rw [gaussianNoiseMeasure_def, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hpos k).ne'
  intro hS0
  apply hprod_ne
  exact le_antisymm (hS0 ▸ measure_mono huS) bot_le

/-- Under `gaussianNoiseMeasure n sigma`, any linear combination `sum_k w_k * n_k` has centered
Gaussian law with variance `sigma^2 * sum_k w_k^2` (`main.tex:909-923`). -/
theorem hasLaw_dotProduct_gaussianNoiseMeasure {n : ℕ} (w : Fin n → ℝ) (σ : ℝ) :
    HasLaw (fun noise : Fin n → ℝ ↦ ∑ k : Fin n, w k * noise k)
      (gaussianReal 0 (NNReal.mk (σ ^ 2 * ∑ k : Fin n, w k ^ 2)
        (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k)))))
      (gaussianNoiseMeasure n σ) := by
  let μ : Measure (Fin n → ℝ) := gaussianNoiseMeasure n σ
  let v₀ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hdef : μ = Measure.pi fun _ : Fin n ↦ gaussianReal 0 v₀ :=
    gaussianNoiseMeasure_def n σ
  have hindep : iIndepFun (fun (k : Fin n) (noise : Fin n → ℝ) ↦ noise k) μ := by
    rw [hdef]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcoord : ∀ k : Fin n,
      HasLaw (fun noise : Fin n → ℝ ↦ noise k) (gaussianReal 0 v₀) μ := by
    intro k
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    rw [hdef]
    exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v₀) k).map_eq
  have hsum :=
    PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_const_mul_gaussianReal hindep w hcoord
  have hm : (∑ k : Fin n, w k * 0) = 0 := by simp
  have hv : (∑ k : Fin n, NNReal.mk (w k ^ 2) (sq_nonneg (w k)) * v₀) =
      NNReal.mk (σ ^ 2 * ∑ k : Fin n, w k ^ 2)
        (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k))) := by
    ext
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, v₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simpa only [hm, hv] using hsum

/-- Matrix-transpose-vector action `(W_j^T *v noise) r` has centered Gaussian law with variance
`sigma^2 * sum_k W_j k r ^ 2`. -/
theorem hasLaw_transposeMulVec_gaussianNoiseMeasure {n l : ℕ} (W_j : Matrix (Fin n) (Fin l) ℝ)
    (r : Fin l) (σ : ℝ) :
    HasLaw (fun noise : Fin n → ℝ ↦ (W_jᵀ *ᵥ noise) r)
      (gaussianReal 0 (NNReal.mk (σ ^ 2 * ∑ k : Fin n, W_j k r ^ 2)
        (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (W_j k r)))))
      (gaussianNoiseMeasure n σ) := by
  have hfun : (fun noise : Fin n → ℝ ↦ (W_jᵀ *ᵥ noise) r) =
      fun noise : Fin n → ℝ ↦ ∑ k : Fin n, W_j k r * noise k := by
    ext noise
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  exact hasLaw_dotProduct_gaussianNoiseMeasure (fun k ↦ W_j k r) σ

/-- Expectation of `sum_k w_k * n_k` under `gaussianNoiseMeasure n sigma` is `0`
(`main.tex:911`). -/
theorem integral_dotProduct_gaussianNoiseMeasure {n : ℕ} (w : Fin n → ℝ) (σ : ℝ) :
    ∫ noise : Fin n → ℝ, ∑ k : Fin n, w k * noise k ∂(gaussianNoiseMeasure n σ) = 0 := by
  have hlaw := hasLaw_dotProduct_gaussianNoiseMeasure w σ
  have hmap : ∫ noise : Fin n → ℝ, ∑ k : Fin n, w k * noise k ∂(gaussianNoiseMeasure n σ) =
      ∫ x : ℝ, id x ∂((gaussianNoiseMeasure n σ).map
        (fun noise : Fin n → ℝ ↦ ∑ k : Fin n, w k * noise k)) :=
    (integral_map hlaw.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, hlaw.map_eq]
  exact integral_id_gaussianReal

/-- Variance of `sum_k w_k * n_k` under `gaussianNoiseMeasure n sigma` is
`sigma^2 * sum_k w_k^2` (`main.tex:920-921`). -/
theorem variance_dotProduct_gaussianNoiseMeasure {n : ℕ} (w : Fin n → ℝ) (σ : ℝ) :
    Var[fun noise : Fin n → ℝ ↦ ∑ k : Fin n, w k * noise k; gaussianNoiseMeasure n σ] =
      σ ^ 2 * ∑ k : Fin n, w k ^ 2 := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2 * ∑ k : Fin n, w k ^ 2)
    (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k)))
  have hlaw := hasLaw_dotProduct_gaussianNoiseMeasure w σ
  have hvar : Var[fun noise : Fin n → ℝ ↦ ∑ k : Fin n, w k * noise k;
      gaussianNoiseMeasure n σ] = Var[id; gaussianReal 0 v] := by
    rw [← hlaw.map_eq]
    symm
    exact variance_map aemeasurable_id hlaw.aemeasurable
  rw [hvar, variance_id_gaussianReal]
  rfl

/-- Erratum witness for `main.tex:921, 932`: `main.tex:921` wrote `sigma^2 ||w||_2` instead of
`sigma^2 ||w||_2^2`; for `sigma = 1`, `w = ![2]`, the true variance is `4 != 2`. -/
theorem erratum_dotProduct_variance_norm_false :
    let w : Fin 1 → ℝ := fun _ ↦ 2
    let σ : ℝ := 1
    Var[fun noise : Fin 1 → ℝ ↦ ∑ k : Fin 1, w k * noise k; gaussianNoiseMeasure 1 σ] ≠
      σ ^ 2 * Real.sqrt (∑ k : Fin 1, w k ^ 2) := by
  dsimp only
  rw [variance_dotProduct_gaussianNoiseMeasure]
  have hsum : (∑ _ : Fin 1, (2 : ℝ) ^ 2) = 4 := by norm_num
  rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `s > 0` and `y > 0`, `TauCeti.Probability.logNormalPDFReal 0 s^2 y` equals the paper's
change-of-variables formula `(y * s * sqrt(2 * pi))^{-1} * exp(-(log y)^2 / (2 * s^2))`
(`main.tex:939-941`). -/
theorem logNormalPDFReal_eq_paper_formula {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    TauCeti.Probability.logNormalPDFReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)) y =
      (y * s * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.log y) ^ 2 / (2 * s ^ 2)) := by
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hy]
  have hsqrt : Real.sqrt (2 * Real.pi * s ^ 2) = s * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, mul_comm]
  simp only [sub_zero, NNReal.coe_mk]
  rw [hsqrt, mul_assoc]

/-- Change-of-variables integrand identity
`logNormalPDFReal 0 s^2 (exp d) * exp d = gaussianPDFReal 0 s^2 d` (`main.tex:935-942`). -/
theorem logNormalPDF_mul_exp_eq_gaussianPDFReal (s d : ℝ) :
    TauCeti.Probability.logNormalPDFReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)) (Real.exp d) *
        Real.exp d =
      gaussianPDFReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)) d := by
  rw [TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal (Real.exp_pos d), Real.log_exp]
  have hexp : Real.exp d ≠ 0 := Real.exp_ne_zero d
  field_simp [hexp]

/-- `Y = exp(D)` for `D ~ gaussianReal 0 (NNReal.mk (s^2) _)` (`s != 0`) admits a probability
density with respect to Lebesgue measure (`main.tex:935-942`). -/
theorem hasPDF_exp_gaussianReal {s : ℝ} (hs : s ≠ 0) :
    HasPDF Real.exp (gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) volume := by
  let v : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)
  have hv : v ≠ 0 := by
    intro h0
    exact hs (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  have hlaw : HasLaw Real.exp (TauCeti.Probability.logNormalMeasure 0 v)
      (gaussianReal 0 v) :=
    ⟨Real.measurable_exp.aemeasurable, (TauCeti.Probability.logNormalMeasure_map_exp 0 v).symm⟩
  exact TauCeti.Probability.hasPDF_of_hasLaw_logNormalMeasure hv hlaw

/-- The density of `exp(D)` for `D ~ gaussianReal 0 (NNReal.mk (s^2) _)` (`s != 0`) agrees a.e.
with `TauCeti.Probability.logNormalPDF 0 (NNReal.mk (s^2) _)` (`main.tex:939-941`). -/
theorem pdf_exp_gaussianReal_ae_eq {s : ℝ} (hs : s ≠ 0) :
    pdf Real.exp (gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))) volume =ᵐ[volume]
      TauCeti.Probability.logNormalPDF 0 (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
  let v : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)
  have hv : v ≠ 0 := by
    intro h0
    exact hs (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  have hlaw : HasLaw Real.exp (TauCeti.Probability.logNormalMeasure 0 v)
      (gaussianReal 0 v) :=
    ⟨Real.measurable_exp.aemeasurable, (TauCeti.Probability.logNormalMeasure_map_exp 0 v).symm⟩
  exact TauCeti.Probability.pdf_eq_logNormalPDF_of_hasLaw_logNormalMeasure hv hlaw

/-- Rational map `X(y) = y / (1 + h * (y - 1))` (`main.tex:946`). -/
noncomputable def noisyHiddenScaleOfExp (h y : ℝ) : ℝ :=
  y / (1 + h * (y - 1))

/-- Unfolding formula for `noisyHiddenScaleOfExp`. -/
lemma noisyHiddenScaleOfExp_def (h y : ℝ) :
    noisyHiddenScaleOfExp h y = y / (1 + h * (y - 1)) := by rfl

/-- Evaluation lemma for `noisyHiddenScaleOfExp`. -/
@[simp] lemma noisyHiddenScaleOfExp_apply (h y : ℝ) :
    noisyHiddenScaleOfExp h y = y / (1 + h * (y - 1)) := by rfl

/-- Relation `noisyHiddenScaleOfExp h (exp d) = noisyHiddenScale h d`. -/
lemma noisyHiddenScaleOfExp_exp (h d : ℝ) :
    noisyHiddenScaleOfExp h (Real.exp d) = noisyHiddenScale h d := by
  simp only [noisyHiddenScaleOfExp_apply, noisyHiddenScale_apply]
  ring_nf

/-- True algebraic inverse `g(h, x) = x * (1 - h) / (1 - h * x)` of `X(y) = y / (1 + h(y - 1))`
for `h in [0, 1)`. -/
noncomputable def noisyHiddenScaleInv (h x : ℝ) : ℝ :=
  x * (1 - h) / (1 - h * x)

/-- Unfolding formula for `noisyHiddenScaleInv`. -/
lemma noisyHiddenScaleInv_def (h x : ℝ) :
    noisyHiddenScaleInv h x = x * (1 - h) / (1 - h * x) := by rfl

/-- Evaluation lemma for `noisyHiddenScaleInv`. -/
@[simp] lemma noisyHiddenScaleInv_apply (h x : ℝ) :
    noisyHiddenScaleInv h x = x * (1 - h) / (1 - h * x) := by rfl

/-- For `h in [0, 1)` and `y > 0`, `X(y) = y / (1 + h * (y - 1))` satisfies `h * X(y) < 1` and
inverts exactly via `noisyHiddenScaleInv h`. -/
theorem noisyHiddenScaleInv_left_inv {h y : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) (hy : 0 < y) :
    h * noisyHiddenScaleOfExp h y < 1 ∧
      noisyHiddenScaleInv h (noisyHiddenScaleOfExp h y) = y := by
  have hden : 0 < 1 + h * (y - 1) := by nlinarith
  have h1mx : 1 - h * noisyHiddenScaleOfExp h y = (1 - h) / (1 + h * (y - 1)) := by
    rw [noisyHiddenScaleOfExp_apply]
    field_simp [hden.ne']
    ring
  refine ⟨?_, ?_⟩
  · linarith [div_pos (sub_pos.mpr hh1) hden]
  · rw [noisyHiddenScaleInv_apply, h1mx, noisyHiddenScaleOfExp_apply]
    have h1mh : 1 - h ≠ 0 := (sub_pos.mpr hh1).ne'
    field_simp [hden.ne', h1mh]

/-- Right inverse identity `X(noisyHiddenScaleInv h x) = x` whenever `h != 1` and
`1 - h * x != 0`. -/
theorem noisyHiddenScaleInv_right_inv {h x : ℝ} (hh1 : h ≠ 1) (hx : 1 - h * x ≠ 0) :
    noisyHiddenScaleOfExp h (noisyHiddenScaleInv h x) = x := by
  rw [noisyHiddenScaleOfExp_apply, noisyHiddenScaleInv_apply]
  have h1mh : 1 - h ≠ 0 := sub_ne_zero.mpr (Ne.symm hh1)
  have hx' : 1 - x * h ≠ 0 := by simpa only [mul_comm h x] using hx
  have hden : 1 + h * (x * (1 - h) / (1 - h * x) - 1) = (1 - h) / (1 - h * x) := by
    field_simp [hx]
    ring
  rw [hden]
  field_simp [hx, hx', h1mh]

/-- Exact derivative of the true inverse `x |-> x * (1 - h) / (1 - h * x)` at any `x` with
`1 - h * x != 0`: `(1 - h) / (1 - h * x)^2`. -/
theorem hasDerivAt_noisyHiddenScaleInv {h x : ℝ} (hx : 1 - h * x ≠ 0) :
    HasDerivAt (noisyHiddenScaleInv h) ((1 - h) / (1 - h * x) ^ 2) x := by
  have hfn : noisyHiddenScaleInv h = fun t ↦ t * (1 - h) / (1 - h * t) := by
    ext t; exact noisyHiddenScaleInv_apply h t
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (1 - h)) (1 - h) x := by
    simpa using (hasDerivAt_id x).mul_const (1 - h)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - h * t) (-h) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul h)
  convert hnum.fun_div hden hx using 1
  field_simp [hx]
  ring

/-- Counterexample refuting `main.tex:954` (`eq:yandx`): at `h = 1 / 2`, `y = 2`,
`x = X(2) = 4 / 3`, the paper's `x / (1 - h * x + h)` evaluates to `8 / 5 != 2`, while the
true inverse `noisyHiddenScaleInv h x` evaluates to `2`. -/
theorem erratum_inverse_formula_false :
    let h : ℝ := 1 / 2
    let y : ℝ := 2
    let x := noisyHiddenScaleOfExp h y
    x = 4 / 3 ∧ x / (1 - h * x + h) = 8 / 5 ∧ x / (1 - h * x + h) ≠ y ∧
      noisyHiddenScaleInv h x = y := by
  norm_num [noisyHiddenScaleOfExp_apply, noisyHiddenScaleInv_apply]

/-- Counterexample refuting `main.tex:959` (`eq:derv`): at `h = 1 / 2`, `x = 4 / 3`, the
paper's derivative `(1 + h) / (1 - h * x + h)^2 = 54 / 25` disagrees with the true derivative
`(1 - h) / (1 - h * x)^2 = 9 / 2`. -/
theorem erratum_inverse_deriv_false :
    let h : ℝ := 1 / 2
    let x : ℝ := 4 / 3
    (1 + h) / (1 - h * x + h) ^ 2 = 54 / 25 ∧
      (1 - h) / (1 - h * x) ^ 2 = 9 / 2 ∧
      (1 + h) / (1 - h * x + h) ^ 2 ≠ (1 - h) / (1 - h * x) ^ 2 := by
  norm_num

/-- Max order-statistics CDF identity under i.i.d. centered Gaussians (`main.tex:980-985`):
for `N >= 1`, `l > 0`, and any `X : R -> R`,
`Pr[l * max_s X(omega_s) < 1] = (gaussianReal 0 v {d | X d < 1 / l})^N`. -/
theorem prob_scaledMax_lt_one_eq {N : ℕ} [NeZero N] (v : ℝ≥0) {l : ℝ} (hl : 0 < l)
    (X : ℝ → ℝ) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v)
      {ω : Fin N → ℝ |
        l * Finset.sup' Finset.univ Finset.univ_nonempty (fun s ↦ X (ω s)) < 1} =
      (gaussianReal 0 v {d : ℝ | X d < 1 / l}) ^ N := by
  have hset : {ω : Fin N → ℝ |
      l * Finset.sup' Finset.univ Finset.univ_nonempty (fun s ↦ X (ω s)) < 1} =
      Set.univ.pi fun _ : Fin N ↦ {d : ℝ | X d < 1 / l} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [mul_comm, ← lt_div_iff₀ hl, Finset.sup'_lt_iff]
    simp only [Finset.mem_univ, forall_true_left]
  rw [hset, Measure.pi_pi]
  simp

end AppendixFII

/-! ### 3. Case-2 Disproofs of Proposition 4 (`main.tex:414, 418-421`) -/

section Proposition4Disproof

/-- At `h = 0`, `noisyHiddenScale 0 d = exp d`. -/
lemma noisyHiddenScale_zero (d : ℝ) : noisyHiddenScale 0 d = Real.exp d := by
  simp [noisyHiddenScale_apply]

/-- At `h = 1`, `noisyHiddenScale 1 d = 1` identically in `d`. -/
lemma noisyHiddenScale_one (d : ℝ) : noisyHiddenScale 1 d = 1 := by
  simp only [noisyHiddenScale_apply, mul_one, add_sub_cancel]
  exact div_self (Real.exp_ne_zero d)

/-- At `d = 0`, `noisyHiddenScale h 0 = 1`. -/
lemma noisyHiddenScale_eval_zero (h : ℝ) : noisyHiddenScale h 0 = 1 := by
  simp [noisyHiddenScale_apply]

/-- Key lower bound 1: for `h in [0, 1]` and `d >= 0`, `1 <= noisyHiddenScale h d`. -/
lemma one_le_noisyHiddenScale_of_nonneg {h d : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hd : 0 ≤ d) :
    1 ≤ noisyHiddenScale h d := by
  rw [noisyHiddenScale_apply]
  have hexp : 1 ≤ Real.exp d := Real.one_le_exp hd
  have hden_pos : 0 < 1 + (Real.exp d - 1) * h := by
    have h1 : 0 ≤ (Real.exp d - 1) * h := mul_nonneg (sub_nonneg.mpr hexp) hh0
    linarith
  rw [one_le_div hden_pos]
  nlinarith

/-- Key lower bound 2a: for `h in [0, 1]` and `d <= 0`, `exp d <= noisyHiddenScale h d`. -/
lemma exp_le_noisyHiddenScale_of_nonpos {h d : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hd : d ≤ 0) :
    Real.exp d ≤ noisyHiddenScale h d := by
  rw [noisyHiddenScale_apply]
  have hexp_le : Real.exp d ≤ 1 := Real.exp_le_one_iff.mpr hd
  have hden_pos : 0 < 1 + (Real.exp d - 1) * h := by
    have hrew : 1 + (Real.exp d - 1) * h = (1 - h) + h * Real.exp d := by ring
    rw [hrew]
    by_cases hh : h = 0
    · subst hh; norm_num
    · have hhpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh)
      linarith [sub_nonneg.mpr hh1, mul_pos hhpos (Real.exp_pos d)]
  have hden_le : 1 + (Real.exp d - 1) * h ≤ 1 := by
    have hmul : (Real.exp d - 1) * h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hexp_le) hh0
    linarith
  exact (le_div_iff₀ hden_pos).mpr (by nlinarith [Real.exp_pos d])

/-- Key lower bound 2b: for `h in [0, 1]` and `-log 2 < d`, `1 / 2 < noisyHiddenScale h d`. -/
lemma half_lt_noisyHiddenScale_of_neg_log_two_lt {h d : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hd : -Real.log 2 < d) : 1 / 2 < noisyHiddenScale h d := by
  by_cases hd0 : 0 ≤ d
  · exact lt_of_lt_of_le (by norm_num) (one_le_noisyHiddenScale_of_nonneg hh0 hh1 hd0)
  · have hhalf : (1 / 2 : ℝ) < Real.exp d := by
      have hexp : Real.exp (-Real.log 2) < Real.exp d := Real.exp_lt_exp.mpr hd
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at hexp
      linarith
    exact lt_of_lt_of_le hhalf (exp_le_noisyHiddenScale_of_nonpos hh0 hh1 (le_of_not_ge hd0))

/-- Key implication 3: for `h in [0, 1]`, `noisyHiddenScale h d < 1 -> d < 0`. -/
lemma lt_zero_of_noisyHiddenScale_lt_one {h d : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hscale : noisyHiddenScale h d < 1) : d < 0 := by
  by_contra hge
  exact not_le_of_gt hscale (one_le_noisyHiddenScale_of_nonneg hh0 hh1 (not_lt.mp hge))

/-- Exact threshold characterization for `h in [0, 1)` and `l >= 1`:
`noisyHiddenScale h d < 1 / l <-> d < log ((1 - h) / (l - h))`. -/
lemma noisyHiddenScale_lt_inv_nat_iff {h d : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) {l : ℕ}
    (hl : 1 ≤ l) :
    noisyHiddenScale h d < 1 / (l : ℝ) ↔ d < Real.log ((1 - h) / ((l : ℝ) - h)) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hl
  have hden_pos : 0 < 1 + (Real.exp d - 1) * h := by
    have hrew : 1 + (Real.exp d - 1) * h = (1 - h) + h * Real.exp d := by ring
    rw [hrew]
    linarith [sub_pos.mpr hh1, mul_nonneg hh0 (Real.exp_pos d).le]
  have hlmh_pos : 0 < (l : ℝ) - h := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hnum_pos : 0 < (1 - h) / ((l : ℝ) - h) := div_pos (sub_pos.mpr hh1) hlmh_pos
  rw [noisyHiddenScale_apply, div_lt_div_iff₀ hden_pos hl_pos, one_mul]
  have hlin : Real.exp d * (l : ℝ) < 1 + (Real.exp d - 1) * h ↔
      Real.exp d < (1 - h) / ((l : ℝ) - h) := by
    rw [lt_div_iff₀ hlmh_pos]
    constructor <;> intro hlt <;> linarith
  rw [hlin, ← Real.lt_log_iff_exp_lt hnum_pos]

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `d |-> noisyHiddenScale h d` for `h in [0, 1]`. -/
lemma continuous_noisyHiddenScale {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    Continuous (noisyHiddenScale h) := by
  have hfn : noisyHiddenScale h = fun d ↦ Real.exp d / (1 + (Real.exp d - 1) * h) := by
    ext d; exact noisyHiddenScale_apply h d
  rw [hfn]
  refine Continuous.div Real.continuous_exp ?_ fun d ↦ ?_
  · fun_prop
  · have hrew : 1 + (Real.exp d - 1) * h = (1 - h) + h * Real.exp d := by ring
    rw [hrew]
    by_cases hh : h = 0
    · subst hh; norm_num
    · have hhpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh)
      exact ne_of_gt (by linarith [sub_nonneg.mpr hh1, mul_pos hhpos (Real.exp_pos d)])

/-- Continuity of `noise |-> noisyTotalScale W_j h_j noise` when `h_j r in [0, 1]` for all `r`. -/
lemma continuous_noisyTotalScale {n l : ℕ} (W_j : Matrix (Fin n) (Fin l) ℝ)
    {h_j : Fin l → ℝ} (hh : ∀ r, h_j r ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (noisyTotalScale W_j h_j) := by
  have hfn : noisyTotalScale W_j h_j =
      fun noise ↦ ∑ r : Fin l, noisyHiddenScale (h_j r) (∑ k : Fin n, W_j k r * noise k) := by
    ext noise
    rw [noisyTotalScale_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  rw [hfn]
  refine continuous_finset_sum_real Finset.univ fun r _ ↦ ?_
  refine (continuous_noisyHiddenScale (hh r).1 (hh r).2).comp ?_
  exact continuous_finset_sum_real Finset.univ fun k _ ↦
    continuous_const.mul (continuous_apply k)

private lemma gaussianReal_zero_Iio_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Iio 0) = (1 / 2 : ℝ≥0∞) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hsplit : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq]
  have hIio_eq_Iic : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Iic 0) := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} := Set.disjoint_singleton_right.mpr (by simp)
    rw [hsplit, measure_union hdisj (MeasurableSet.singleton 0), measure_singleton, add_zero]
  have hcdf : (gaussianReal 0 v).real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 hv
  rw [hIio_eq_Iic, ← ofReal_measureReal, hcdf, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Theorem 1 (general `h_j in [0, 1]^l`)**: For all `n`, `2 <= l`, `sigma > 0`, encoder
weights `W_j`, and hidden outputs `h_j in [0, 1]^l`, `Pr[b_j < 1] < 1 / 2`. -/
theorem disproof_prop_prob_b_j_lt_one_of_mem {n l : ℕ} (hl : 2 ≤ l) {σ : ℝ} (hσ : 0 < σ)
    (W_j : Matrix (Fin n) (Fin l) ℝ) {h_j : Fin l → ℝ}
    (hh : ∀ r, h_j r ∈ Set.Icc (0 : ℝ) 1) :
    (gaussianNoiseMeasure n σ) {noise | noisyTotalScale W_j h_j noise < 1} < (1 / 2 : ℝ≥0∞) ∧
      (gaussianNoiseMeasure n σ).real {noise | noisyTotalScale W_j h_j noise < 1} < 1 / 2 := by
  have hreal_of_lt :
      (gaussianNoiseMeasure n σ) {noise | noisyTotalScale W_j h_j noise < 1} < (1 / 2 : ℝ≥0∞) →
      (gaussianNoiseMeasure n σ).real {noise | noisyTotalScale W_j h_j noise < 1} < 1 / 2 := by
    intro hlt
    have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hto := ENNReal.toReal_strict_mono htop hlt
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    simpa only [measureReal_def, hhalf] using hto
  suffices hmain :
      (gaussianNoiseMeasure n σ) {noise | noisyTotalScale W_j h_j noise < 1} < (1 / 2 : ℝ≥0∞) by
    exact ⟨hmain, hreal_of_lt hmain⟩
  let r₀ : Fin l := ⟨0, by omega⟩
  let r₁ : Fin l := ⟨1, by omega⟩
  have hr01 : r₀ ≠ r₁ := by
    intro h
    have : r₀.val = r₁.val := congrArg Fin.val h
    simp [r₀, r₁] at this
  let w₀ : Fin n → ℝ := fun k ↦ W_j k r₀
  let w₁ : Fin n → ℝ := fun k ↦ W_j k r₁
  let D₀ : (Fin n → ℝ) → ℝ := fun noise ↦ ∑ k : Fin n, w₀ k * noise k
  let D₁ : (Fin n → ℝ) → ℝ := fun noise ↦ ∑ k : Fin n, w₁ k * noise k
  have hD₀_eq : ∀ noise, (W_jᵀ *ᵥ noise) r₀ = D₀ noise := fun noise ↦ by
    simp [D₀, w₀, Matrix.mulVec, dotProduct]
  have hD₁_eq : ∀ noise, (W_jᵀ *ᵥ noise) r₁ = D₁ noise := fun noise ↦ by
    simp [D₁, w₁, Matrix.mulVec, dotProduct]
  have hpair_le : ∀ noise,
      noisyHiddenScale (h_j r₀) (D₀ noise) + noisyHiddenScale (h_j r₁) (D₁ noise) ≤
        noisyTotalScale W_j h_j noise := by
    intro noise
    rw [noisyTotalScale_def, ← hD₀_eq, ← hD₁_eq]
    have hsub : ({r₀, r₁} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le :
        ∑ r ∈ ({r₀, r₁} : Finset (Fin l)), noisyHiddenScale (h_j r) ((W_jᵀ *ᵥ noise) r) ≤
          ∑ r : Fin l, noisyHiddenScale (h_j r) ((W_jᵀ *ᵥ noise) r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun r _ _ ↦ (noisyHiddenScale_pos (hh r).1 (hh r).2 _).le
    rwa [Finset.sum_pair hr01] at hsum_le
  by_cases hw0 : w₀ = 0
  · have hA_empty : {noise : Fin n → ℝ | noisyTotalScale W_j h_j noise < 1} = ∅ := by
      ext noise
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hD0_zero : D₀ noise = 0 := by simp [D₀, hw0]
      have hpos1 : 0 < noisyHiddenScale (h_j r₁) (D₁ noise) :=
        noisyHiddenScale_pos (hh r₁).1 (hh r₁).2 _
      have hval0 : noisyHiddenScale (h_j r₀) (D₀ noise) = 1 := by
        rw [hD0_zero, noisyHiddenScale_eval_zero]
      linarith [hpair_le noise]
    rw [hA_empty, measure_empty]
    norm_num
  · have hnorm0_pos : 0 < ∑ k : Fin n, w₀ k ^ 2 := by
      have hex : ∃ k : Fin n, w₀ k ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hw0 (funext hnone)
      rcases hex with ⟨k₀, hk₀⟩
      have hsq_pos : 0 < w₀ k₀ ^ 2 := sq_pos_of_ne_zero hk₀
      exact lt_of_lt_of_le hsq_pos
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (w₀ k)) (Finset.mem_univ k₀))
    let v₀ : ℝ≥0 := NNReal.mk (σ ^ 2 * ∑ k : Fin n, w₀ k ^ 2)
      (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w₀ k)))
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have h0 : σ ^ 2 * ∑ k : Fin n, w₀ k ^ 2 = 0 := congrArg NNReal.toReal hv0
      have hpos : 0 < σ ^ 2 * ∑ k : Fin n, w₀ k ^ 2 := mul_pos (sq_pos_of_pos hσ) hnorm0_pos
      linarith
    have hlaw₀ : HasLaw D₀ (gaussianReal 0 v₀) (gaussianNoiseMeasure n σ) :=
      hasLaw_dotProduct_gaussianNoiseMeasure w₀ σ
    let A : Set (Fin n → ℝ) := {noise | noisyTotalScale W_j h_j noise < 1}
    let B : Set (Fin n → ℝ) := {noise | D₀ noise < 0}
    let S : Set (Fin n → ℝ) :=
      {noise | -Real.log 2 < D₀ noise ∧ D₀ noise < 0 ∧ -Real.log 2 < D₁ noise}
    have hμB : gaussianNoiseMeasure n σ B = (1 / 2 : ℝ≥0∞) := by
      have hB_eq : B = D₀ ⁻¹' Set.Iio 0 := rfl
      rw [hB_eq, ← Measure.map_apply_of_aemeasurable hlaw₀.aemeasurable measurableSet_Iio,
        hlaw₀.map_eq]
      exact gaussianReal_zero_Iio_zero hv₀_ne
    have hAB : A ⊆ B := by
      intro noise hnoise
      change D₀ noise < 0
      by_contra hge
      have hd0 : 0 ≤ D₀ noise := not_lt.mp hge
      have h1 : 1 ≤ noisyHiddenScale (h_j r₀) (D₀ noise) :=
        one_le_noisyHiddenScale_of_nonneg (hh r₀).1 (hh r₀).2 hd0
      have h2 : 0 < noisyHiddenScale (h_j r₁) (D₁ noise) :=
        noisyHiddenScale_pos (hh r₁).1 (hh r₁).2 _
      have hlt : noisyTotalScale W_j h_j noise < 1 := hnoise
      linarith [hpair_le noise]
    have hSB : S ⊆ B := fun _ hnoise ↦ hnoise.2.1
    have hdisj : Disjoint A S := by
      rw [Set.disjoint_left]
      intro noise hA hS
      have h0 : 1 / 2 < noisyHiddenScale (h_j r₀) (D₀ noise) :=
        half_lt_noisyHiddenScale_of_neg_log_two_lt (hh r₀).1 (hh r₀).2 hS.1
      have h1 : 1 / 2 < noisyHiddenScale (h_j r₁) (D₁ noise) :=
        half_lt_noisyHiddenScale_of_neg_log_two_lt (hh r₁).1 (hh r₁).2 hS.2.2
      have hlt : noisyTotalScale W_j h_j noise < 1 := hA
      linarith [hpair_le noise]
    have hcontD₀ : Continuous D₀ :=
      continuous_finset_sum_real Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply k)
    have hcontD₁ : Continuous D₁ :=
      continuous_finset_sum_real Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply k)
    have hS_open : IsOpen S := by
      have hSeq : S = (D₀ ⁻¹' Set.Ioi (-Real.log 2)) ∩ (D₀ ⁻¹' Set.Iio 0) ∩
          (D₁ ⁻¹' Set.Ioi (-Real.log 2)) := by
        ext noise; simp [S, and_assoc]
      rw [hSeq]
      exact ((isOpen_Ioi.preimage hcontD₀).inter (isOpen_Iio.preimage hcontD₀)).inter
        (isOpen_Ioi.preimage hcontD₁)
    have hS_ne : S.Nonempty := by
      let N₀ : ℝ := ∑ k : Fin n, w₀ k ^ 2
      let M₁ : ℝ := |∑ k : Fin n, w₁ k * w₀ k|
      let δ : ℝ := Real.log 2 / (2 * (N₀ + M₁))
      have hNM_pos : 0 < N₀ + M₁ := add_pos_of_pos_of_nonneg hnorm0_pos (abs_nonneg _)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hδ_pos : 0 < δ := div_pos hlog2_pos (by positivity)
      let noise : Fin n → ℝ := fun k ↦ -δ * w₀ k
      refine ⟨noise, ?_, ?_, ?_⟩
      · have hD0v : D₀ noise = -(δ * N₀) := by
          simp only [D₀, noise, N₀, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hδN : δ * N₀ < Real.log 2 := by
          have hden : 0 < 2 * (N₀ + M₁) := by positivity
          have h1 : N₀ / (2 * (N₀ + M₁)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hden (by norm_num)]
            linarith [abs_nonneg (∑ k : Fin n, w₁ k * w₀ k)]
          calc
            δ * N₀ = Real.log 2 * (N₀ / (2 * (N₀ + M₁))) := by
              dsimp only [δ]; ring
            _ ≤ Real.log 2 * (1 / 2) := mul_le_mul_of_nonneg_left h1 hlog2_pos.le
            _ < Real.log 2 := by linarith
        linarith
      · have hD0v : D₀ noise = -(δ * N₀) := by
          simp only [D₀, noise, N₀, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hD0v]
        linarith [mul_pos hδ_pos hnorm0_pos]
      · have hD1v : D₁ noise = -(δ * ∑ k : Fin n, w₁ k * w₀ k) := by
          simp only [D₁, noise, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hle_M1 : -(δ * M₁) ≤ D₁ noise := by
          rw [hD1v]
          have hle : ∑ k : Fin n, w₁ k * w₀ k ≤ M₁ := le_abs_self _
          nlinarith [hδ_pos]
        have hδM : δ * M₁ < Real.log 2 := by
          have hden : 0 < 2 * (N₀ + M₁) := by positivity
          have h1 : M₁ / (2 * (N₀ + M₁)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hden (by norm_num)]
            linarith
          calc
            δ * M₁ = Real.log 2 * (M₁ / (2 * (N₀ + M₁))) := by
              dsimp only [δ]; ring
            _ ≤ Real.log 2 * (1 / 2) := mul_le_mul_of_nonneg_left h1 hlog2_pos.le
            _ < Real.log 2 := by linarith
        linarith
    have : Measure.IsOpenPosMeasure (gaussianNoiseMeasure n σ) :=
      isOpenPosMeasure_gaussianNoiseMeasure n hσ.ne'
    have hμS_pos : 0 < gaussianNoiseMeasure n σ S :=
      hS_open.measure_pos (gaussianNoiseMeasure n σ) hS_ne
    have hsum_le : gaussianNoiseMeasure n σ A + gaussianNoiseMeasure n σ S ≤ (1 / 2 : ℝ≥0∞) := by
      calc
        gaussianNoiseMeasure n σ A + gaussianNoiseMeasure n σ S
            = gaussianNoiseMeasure n σ (A ∪ S) :=
          (measure_union hdisj hS_open.measurableSet).symm
        _ ≤ gaussianNoiseMeasure n σ B := measure_mono (Set.union_subset hAB hSB)
        _ = (1 / 2 : ℝ≥0∞) := hμB
    by_contra hge
    have hle : (1 / 2 : ℝ≥0∞) ≤ gaussianNoiseMeasure n σ A := not_lt.mp hge
    have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hlt : (1 / 2 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) + gaussianNoiseMeasure n σ S :=
      ENNReal.lt_add_right htop hμS_pos.ne'
    have hle2 : (1 / 2 : ℝ≥0∞) + gaussianNoiseMeasure n σ S ≤ (1 / 2 : ℝ≥0∞) :=
      le_trans (add_le_add hle le_rfl) hsum_le
    exact (lt_of_lt_of_le hlt hle2).false

/-- **Theorem 1 (exact sigmoid `h_j` specialization)**: For all `n`, `2 <= l`, `sigma > 0`,
encoder weights `W_j`, and user input `x_j`, with `h_{j,r} = sigmoid((W_j^T x_j)_r)`,
`Pr[b_j < 1] < 1 / 2` (`main.tex:419`). -/
theorem disproof_prop_prob_b_j_lt_one {n l : ℕ} (hl : 2 ≤ l) {σ : ℝ} (hσ : 0 < σ)
    (W_j : Matrix (Fin n) (Fin l) ℝ) (x_j : Fin n → ℝ) :
    let h_j : Fin l → ℝ := fun r ↦ Real.sigmoid ((W_jᵀ *ᵥ x_j) r)
    (gaussianNoiseMeasure n σ) {noise | noisyTotalScale W_j h_j noise < 1} < (1 / 2 : ℝ≥0∞) ∧
      (gaussianNoiseMeasure n σ).real {noise | noisyTotalScale W_j h_j noise < 1} < 1 / 2 :=
  disproof_prop_prob_b_j_lt_one_of_mem hl hσ W_j
    fun _ ↦ ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩

/-- **Theorem 2**: For `b_max(omega) = l * sup_s X(omega_s)` under i.i.d. `N(0, v)^N` with
`0 < v`, `h in [0, 1]`, `1 <= l`, `1 <= N`, and either `2 <= l` or `2 <= N`,
`Pr[b_max < 1] < 1 / 2` (`main.tex:414, 419`). -/
theorem disproof_prop_prob_b_max_lt_one {l N : ℕ} (hl : 1 ≤ l) [NeZero N]
    (hlN : 2 ≤ l ∨ 2 ≤ N) {v : ℝ≥0} (hv : 0 < v) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    let μ := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
    μ {ω : Fin N → ℝ |
        (l : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
          (fun s ↦ noisyHiddenScale h (ω s)) < 1} < (1 / 2 : ℝ≥0∞) ∧
      μ.real {ω : Fin N → ℝ |
        (l : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
          (fun s ↦ noisyHiddenScale h (ω s)) < 1} < 1 / 2 := by
  intro μ
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hl
  have hN_pos : 0 < N := NeZero.pos N
  have hprod : μ {ω : Fin N → ℝ |
      (l : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
        (fun s ↦ noisyHiddenScale h (ω s)) < 1} =
      (gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)}) ^ N :=
    prob_scaledMax_lt_one_eq v hl_pos (noisyHiddenScale h)
  have hmain : (gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)}) ^ N <
      (1 / 2 : ℝ≥0∞) := by
    by_cases hh_eq : h = 1
    · subst hh_eq
      have hempty : {d : ℝ | noisyHiddenScale 1 d < 1 / (l : ℝ)} = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, noisyHiddenScale_one, Set.mem_empty_iff_false, iff_false,
          not_lt]
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        exact div_le_one_of_le₀ hl1 (by positivity)
      rw [hempty, measure_empty, zero_pow hN_pos.ne']
      norm_num
    · have hsub_Iio : {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)} ⊆ Set.Iio 0 := by
        intro d hd
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        have hlt1 : noisyHiddenScale h d < 1 :=
          lt_of_lt_of_le hd (div_le_one_of_le₀ hl1 (by positivity))
        exact lt_zero_of_noisyHiddenScale_lt_one hh0 hh1 hlt1
      have hp_le_half : gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)} ≤
          (1 / 2 : ℝ≥0∞) :=
        (measure_mono hsub_Iio).trans_eq (gaussianReal_zero_Iio_zero hv.ne')
      have hhalf_enn : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rcases hlN with hl2 | hN2
      · have hsub_Iic : {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)} ⊆ Set.Iic (-Real.log 2) := by
          intro d hd
          change d ≤ -Real.log 2
          by_contra hgt
          have hd_gt : -Real.log 2 < d := not_le.mp hgt
          have hhalf : 1 / 2 < noisyHiddenScale h d :=
            half_lt_noisyHiddenScale_of_neg_log_two_lt hh0 hh1 hd_gt
          have hinv_le : 1 / (l : ℝ) ≤ 1 / 2 := by
            have hl2r : (2 : ℝ) ≤ l := by exact_mod_cast hl2
            exact one_div_le_one_div_of_le (by norm_num) hl2r
          linarith [Set.mem_ofPred_eq.mp hd]
        have hcdf_lt : cdf (gaussianReal 0 v) (-Real.log 2) < 1 / 2 := by
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hst := TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv.ne'
            (show -Real.log 2 < 0 by linarith)
          rwa [TauCeti.Probability.cdf_gaussianReal_self 0 hv.ne'] at hst
        have hp_lt_half : gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)} <
            (1 / 2 : ℝ≥0∞) := by
          calc
            gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)}
                ≤ gaussianReal 0 v (Set.Iic (-Real.log 2)) := measure_mono hsub_Iic
            _ = ENNReal.ofReal (cdf (gaussianReal 0 v) (-Real.log 2)) := by
              rw [cdf_eq_real, ofReal_measureReal]
            _ < ENNReal.ofReal (1 / 2 : ℝ) :=
              (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hcdf_lt
            _ = (1 / 2 : ℝ≥0∞) := hhalf_enn
        have hp_le_one : gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)} ≤ 1 :=
          le_trans hp_le_half (by norm_num)
        have hpow_le : (gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)}) ^ N ≤
            gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)} :=
          pow_le_of_le_one bot_le hp_le_one hN_pos.ne'
        exact lt_of_le_of_lt hpow_le hp_lt_half
      · have hsq_lt : (1 / 2 : ℝ≥0∞) ^ 2 < (1 / 2 : ℝ≥0∞) := by
          rw [← hhalf_enn, ← ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
          norm_num
        calc
          (gaussianReal 0 v {d : ℝ | noisyHiddenScale h d < 1 / (l : ℝ)}) ^ N
              ≤ (1 / 2 : ℝ≥0∞) ^ N := pow_le_pow_left' hp_le_half N
          _ ≤ (1 / 2 : ℝ≥0∞) ^ 2 :=
            pow_le_pow_right_of_le_one' (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1) hN2
          _ < (1 / 2 : ℝ≥0∞) := hsq_lt
  rw [hprod]
  refine ⟨hmain, ?_⟩
  have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hto := ENNReal.toReal_strict_mono htop hmain
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  simpa only [measureReal_def, hprod, hhalf] using hto

/-- Exact event equality `hatDelta^[N] < hatDelta <-> b_j < 1` for `n >= 1` (`main.tex:419`). -/
theorem prob_hatDeltaN_lt_hatDelta_eq {n l : ℕ} (hn : 1 ≤ n) (σ : ℝ)
    (W_j : Matrix (Fin n) (Fin l) ℝ) (h_j : Fin l → ℝ) (c_j : ℝ) :
    (gaussianNoiseMeasure n σ)
        {noise | noisyTotalScale W_j h_j noise * spofSensitivityBound n +
          (n : ℝ) * c_j * (c_j / 2 + 2) < lossStabSensitivity n c_j} =
      (gaussianNoiseMeasure n σ) {noise | noisyTotalScale W_j h_j noise < 1} := by
  have hpos : 0 < spofSensitivityBound n := spofSensitivityBound_pos hn
  congr 1
  ext noise
  simp only [Set.mem_ofPred_eq, lossStabSensitivity_apply]
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- **Theorem 3 (general `h_j in [0, 1]^l`)**: For `n >= 1`, `2 <= l`, `sigma > 0`,
`Pr[hatDelta^[N] < hatDelta] < 1 / 2` (`main.tex:419`). -/
theorem disproof_prop_prob_hatDelta_lt_of_mem {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l)
    {σ : ℝ} (hσ : 0 < σ) (W_j : Matrix (Fin n) (Fin l) ℝ) {h_j : Fin l → ℝ}
    (hh : ∀ r, h_j r ∈ Set.Icc (0 : ℝ) 1) (c_j : ℝ) :
    (gaussianNoiseMeasure n σ).real
        {noise | noisyTotalScale W_j h_j noise * spofSensitivityBound n +
          (n : ℝ) * c_j * (c_j / 2 + 2) < lossStabSensitivity n c_j} < 1 / 2 := by
  have heq := prob_hatDeltaN_lt_hatDelta_eq hn σ W_j h_j c_j
  rw [measureReal_def, heq, ← measureReal_def]
  exact (disproof_prop_prob_b_j_lt_one_of_mem hl hσ W_j hh).2

/-- **Theorem 3 (exact sigmoid `h_j` specialization)**: For `n >= 1`, `2 <= l`, `sigma > 0`,
encoder weights `W_j`, user input `x_j`, and loss-stabilization constant `c_j`,
`Pr[hatDelta^[N] < hatDelta] < 1 / 2` (`main.tex:419`). -/
theorem disproof_prop_prob_hatDelta_lt {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l)
    {σ : ℝ} (hσ : 0 < σ) (W_j : Matrix (Fin n) (Fin l) ℝ) (x_j : Fin n → ℝ) (c_j : ℝ) :
    let h_j : Fin l → ℝ := fun r ↦ Real.sigmoid ((W_jᵀ *ᵥ x_j) r)
    (gaussianNoiseMeasure n σ).real
        {noise | noisyTotalScale W_j h_j noise * spofSensitivityBound n +
          (n : ℝ) * c_j * (c_j / 2 + 2) < lossStabSensitivity n c_j} < 1 / 2 :=
  disproof_prop_prob_hatDelta_lt_of_mem hn hl hσ W_j
    (fun _ ↦ ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩) c_j

/-- **Theorem 4**: Under the i.i.d. coordinate model
`Measure.pi (fun _ : Fin l ↦ gaussianReal 0 v)` with `v > 0`, `h in [0, 1]^l`, and `2 <= l`,
`Pr[b_j < 1] <= (1 / 2)^l < 1 / 2`. -/
theorem disproof_prop_prob_iid_b_j_lt_one {l : ℕ} (hl : 2 ≤ l) {v : ℝ≥0} (hv : 0 < v)
    {h : Fin l → ℝ} (hh : ∀ r, h r ∈ Set.Icc (0 : ℝ) 1) :
    let μ := Measure.pi fun _ : Fin l ↦ gaussianReal 0 v
    μ.real {d : Fin l → ℝ | (∑ r : Fin l, noisyHiddenScale (h r) (d r)) < 1} ≤
        (1 / 2 : ℝ) ^ l ∧
      μ.real {d : Fin l → ℝ | (∑ r : Fin l, noisyHiddenScale (h r) (d r)) < 1} < 1 / 2 := by
  intro μ
  have hsub : {d : Fin l → ℝ | (∑ r : Fin l, noisyHiddenScale (h r) (d r)) < 1} ⊆
      Set.univ.pi fun _ : Fin l ↦ Set.Iio (0 : ℝ) := by
    intro d hd r _
    have hsingle : noisyHiddenScale (h r) (d r) ≤ ∑ r' : Fin l, noisyHiddenScale (h r') (d r') :=
      Finset.single_le_sum (fun r' _ ↦ (noisyHiddenScale_pos (hh r').1 (hh r').2 (d r')).le)
        (Finset.mem_univ r)
    exact lt_zero_of_noisyHiddenScale_lt_one (hh r).1 (hh r).2 (lt_of_le_of_lt hsingle hd)
  have hmeas_le : μ {d : Fin l → ℝ | (∑ r : Fin l, noisyHiddenScale (h r) (d r)) < 1} ≤
      (1 / 2 : ℝ≥0∞) ^ l := by
    calc
      μ {d : Fin l → ℝ | (∑ r : Fin l, noisyHiddenScale (h r) (d r)) < 1}
          ≤ μ (Set.univ.pi fun _ : Fin l ↦ Set.Iio (0 : ℝ)) := measure_mono hsub
      _ = ∏ _ : Fin l, gaussianReal 0 v (Set.Iio 0) := Measure.pi_pi _ _
      _ = (1 / 2 : ℝ≥0∞) ^ l := by
        simp [gaussianReal_zero_Iio_zero hv.ne']
  have hreal_le : μ.real {d : Fin l → ℝ | (∑ r : Fin l, noisyHiddenScale (h r) (d r)) < 1} ≤
      (1 / 2 : ℝ) ^ l := by
    have hto := ENNReal.toReal_mono (by simp) hmeas_le
    have hpow : ((1 / 2 : ℝ≥0∞) ^ l).toReal = (1 / 2 : ℝ) ^ l := by
      simp
    simpa only [measureReal_def, hpow] using hto
  have hpow_lt : (1 / 2 : ℝ) ^ l < 1 / 2 := by
    calc
      (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      _ < 1 / 2 := by norm_num
  exact ⟨hreal_le, lt_of_le_of_lt hreal_le hpow_lt⟩

/-- Direct negation of Proposition 4's "for sufficiently large `sigma`, `Pr[b_j < 1] >= 1/2`"
claim (`main.tex:414, 419`). -/
theorem not_exists_large_sigma_prop_prob {n l : ℕ} (hl : 2 ≤ l)
    (W_j : Matrix (Fin n) (Fin l) ℝ) (x_j : Fin n → ℝ) :
    let h_j : Fin l → ℝ := fun r ↦ Real.sigmoid ((W_jᵀ *ᵥ x_j) r)
    ¬ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
      1 / 2 ≤ (gaussianNoiseMeasure n σ).real {noise | noisyTotalScale W_j h_j noise < 1} := by
  intro h_j ⟨σ₀, hσ₀, hforall⟩
  have hlt := (disproof_prop_prob_b_j_lt_one hl hσ₀ W_j x_j).2
  linarith [hforall σ₀ le_rfl]

/-- Direct negation of `main.tex:414` (`Pr[b_max < 1] >= 1/2` for sufficiently large `sigma`). -/
theorem not_prop_prob_b_max_ge_half {l N : ℕ} (hl : 1 ≤ l) [NeZero N] (hlN : 2 ≤ l ∨ 2 ≤ N)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) {c : ℝ} (hc : 0 < c) :
    ¬ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
      1 / 2 ≤ (Measure.pi fun _ : Fin N ↦
        gaussianReal 0 (NNReal.mk (σ ^ 2 * c) (mul_nonneg (sq_nonneg σ) hc.le))).real
        {ω : Fin N → ℝ |
          (l : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
            (fun s ↦ noisyHiddenScale h (ω s)) < 1} := by
  rintro ⟨σ₀, hσ₀, hforall⟩
  let v : ℝ≥0 := NNReal.mk (σ₀ ^ 2 * c) (mul_nonneg (sq_nonneg σ₀) hc.le)
  have hv : 0 < v := by
    change 0 < σ₀ ^ 2 * c
    exact mul_pos (sq_pos_of_pos hσ₀) hc
  have hlt := (disproof_prop_prob_b_max_lt_one hl hlN hv hh0 hh1).2
  linarith [hforall σ₀ le_rfl]

/-- **Theorem 5 (Non-vacuity on WBAN dimensions)**: There exist normalized datasets `D, D'` with
`HammingDistOne D D'`, nonzero encoder/decoder weights `W, W_hat`, and WBAN parameters
(`n = 14`, `l = 7`, `m = 2`, `sigma = 5`, `epsilon = 1`, `c_j = 5 / 2`) witnessing all standing
and local hypotheses jointly while `Pr[b_j < 1] < 1 / 2`, `Pr[hatDelta^[N] < hatDelta] < 1 / 2`,
and `Pr[b_max < 1] < 1 / 2`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (D D' : Fin 2 → Fin 14 → ℝ) (W : Fin 2 → Matrix (Fin 14) (Fin 7) ℝ)
      (W_hat : Matrix (Fin (2 * 7)) (Fin 14) ℝ),
      let σ : ℝ := 5
      let ε : ℝ := 1
      let c_j : ℝ := 5 / 2
      0 < σ ∧ 0 < ε ∧ 0 < c_j ∧
      IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      W 0 ≠ 0 ∧ W_hat ≠ 0 ∧ 0 < daTotalLoss W W_hat D ∧
      (∀ r : Fin 7, daHidden W D 0 r ∈ Set.Ioo (0 : ℝ) 1) ∧
      (gaussianNoiseMeasure 14 σ).real
        {noise | noisyTotalScale (W 0) (daHidden W D 0) noise < 1} < 1 / 2 ∧
      (gaussianNoiseMeasure 14 σ).real
        {noise | noisyTotalScale (W 0) (daHidden W D 0) noise * spofSensitivityBound 14 +
          (14 : ℝ) * c_j * (c_j / 2 + 2) < lossStabSensitivity 14 c_j} < 1 / 2 ∧
      (Measure.pi fun _ : Fin 2 ↦
          gaussianReal 0 (NNReal.mk (σ ^ 2 * ∑ k : Fin 14, W 0 k 0 ^ 2)
            (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))).real
        {ω : Fin 2 → ℝ | (7 : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
          (fun s ↦ noisyHiddenScale (daHidden W D 0 0) (ω s)) < 1} < 1 / 2 := by
  let D : Fin 2 → Fin 14 → ℝ := fun j i ↦ if j = 0 ∧ i = 0 then 0 else 1 / 2
  let D' : Fin 2 → Fin 14 → ℝ := fun _ _ ↦ 1 / 2
  let W : Fin 2 → Matrix (Fin 14) (Fin 7) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let W_hat : Matrix (Fin (2 * 7)) (Fin 14) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨D, D', W, W_hat, ?_⟩
  have hD : IsNormalizedDataset D := by
    rw [isNormalizedDataset_iff]
    intro j i; simp only [D]; split_ifs <;> constructor <;> norm_num
  have hD' : IsNormalizedDataset D' := by
    rw [isNormalizedDataset_iff]
    intro _ _; simp only [D']; constructor <;> norm_num
  have hAdj : HammingDistOne D D' := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨0, ?_, fun j hj ↦ ?_⟩
    · intro hEq
      have h0 := congrFun hEq 0
      simp [D, D'] at h0
    · ext i
      simp [D, D', hj]
  have hW0 : W 0 ≠ 0 := by
    intro h0
    have h00 : W 0 0 0 = 0 := by rw [h0]; rfl
    simp [W] at h00
  have hWhat : W_hat ≠ 0 := by
    intro h0
    have h00 : W_hat 0 0 = 0 := by rw [h0]; rfl
    simp [W_hat] at h00
  have hLoss : 0 < daTotalLoss W W_hat D := by
    rw [daTotalLoss_def]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    rw [daUserLoss_def]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hx := (isNormalizedDataset_iff D).mp hD j i
    have h1 : 0 < Real.log (1 + Real.exp (-daLogit W W_hat D j i)) :=
      Real.log_pos (by linarith [Real.exp_pos (-daLogit W W_hat D j i)])
    have h2 : 0 < Real.log (1 + Real.exp (daLogit W W_hat D j i)) :=
      Real.log_pos (by linarith [Real.exp_pos (daLogit W W_hat D j i)])
    have hnn2 : 0 ≤ lossTerm₂ (D j i) (daLogit W W_hat D j i) := by
      rw [lossTerm₂_apply]
      exact mul_nonneg (sub_nonneg.mpr hx.2) h2.le
    by_cases h0 : D j i = 0
    · simp only [lossTerm₁_apply, lossTerm₂_apply, h0, zero_mul, sub_zero, one_mul, zero_add]
      exact h2
    · rw [lossTerm₁_apply]
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hx.1 (Ne.symm h0)) h1) hnn2
  have hHid : ∀ r : Fin 7, daHidden W D 0 r ∈ Set.Ioo (0 : ℝ) 1 :=
    fun r ↦ ⟨daHidden_pos W D 0 r, daHidden_lt_one W D 0 r⟩
  have hHid_Icc : ∀ r : Fin 7, daHidden W D 0 r ∈ Set.Icc (0 : ℝ) 1 :=
    fun r ↦ ⟨(hHid r).1.le, (hHid r).2.le⟩
  have hbj : (gaussianNoiseMeasure 14 5).real
      {noise | noisyTotalScale (W 0) (daHidden W D 0) noise < 1} < 1 / 2 :=
    (disproof_prop_prob_b_j_lt_one_of_mem (by norm_num) (by norm_num) (W 0) hHid_Icc).2
  have hhat : (gaussianNoiseMeasure 14 5).real
      {noise | noisyTotalScale (W 0) (daHidden W D 0) noise * spofSensitivityBound 14 +
        (14 : ℝ) * (5 / 2) * ((5 / 2) / 2 + 2) < lossStabSensitivity 14 (5 / 2)} < 1 / 2 :=
    disproof_prop_prob_hatDelta_lt_of_mem (by norm_num) (by norm_num) (by norm_num) (W 0)
      hHid_Icc (5 / 2)
  have hv_pos : (0 : ℝ≥0) < NNReal.mk (5 ^ 2 * ∑ k : Fin 14, W 0 k 0 ^ 2)
      (mul_nonneg (sq_nonneg 5) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)) := by
    change 0 < 5 ^ 2 * ∑ k : Fin 14, W 0 k 0 ^ 2
    simp [W]
  have hbmax : (Measure.pi fun _ : Fin 2 ↦
      gaussianReal 0 (NNReal.mk (5 ^ 2 * ∑ k : Fin 14, W 0 k 0 ^ 2)
        (mul_nonneg (sq_nonneg 5) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)))).real
      {ω : Fin 2 → ℝ | (7 : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
        (fun s ↦ noisyHiddenScale (daHidden W D 0 0) (ω s)) < 1} < 1 / 2 :=
    (disproof_prop_prob_b_max_lt_one (l := 7) (N := 2) (by norm_num) (Or.inl (by norm_num))
      hv_pos (hHid 0).1.le (hHid 0).2.le).2
  exact ⟨by norm_num, by norm_num, by norm_num, hD, hD', hAdj, hW0, hWhat, hLoss, hHid,
    hbj, hhat, hbmax⟩

end Proposition4Disproof

end Papers.arxiv_2508_15523
