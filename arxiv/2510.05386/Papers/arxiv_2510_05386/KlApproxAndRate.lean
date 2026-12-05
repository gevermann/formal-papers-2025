module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PacBayes.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.OptimizationAnalysis

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Donsker–Varadhan Variational Bound, Rate Optimization, Witness, and Errata

This module establishes Lemma 13 (`lem:approx`), the step-size and scaling optimization algebra
for Theorem 1 (`thm:main`), a non-vacuity witness for the standing assumptions, and counterexamples
for the printed constant discrepancies in Foss and Lamperski (`arXiv:2510.05386v1`).

## Main declarations

- `neg_klDiv_toReal_le_klObjective`, `klObjective_add_klDiv_le_of_sup_approx`,
  `sInf_klObjective_add_klDiv_bounds`: Donsker–Varadhan variational lower bound and uniform
  approximation error upper bound (`lem:approx`).
- `b1Const_eq_product`, `b2Const_eq_product`, `b3Const_eq_split`, `b4Const_eq_product`:
  exact algebraic identities linking `lem:cvx` constants to $b_1, b_2, b_3, b_4$.
- `optAlpha_pos`, `optAlpha_le_one`, `optAlpha_lt_one`, `optR_pos`, `opt_rate_identity`,
  `opt_rate_with_drift_identity`, `expected_klObjective_algAvgTheta_opt_rate_le`:
  optimal step-size $\alpha = 2^{2/3} T^{-2/3}$ and scaling $r$ algebra and end-to-end expected
  error bound (`thm:main`).
- `exists_ballSupport_smoothLogRatio_witness`: concrete 1D Lebesgue-continuous probability witness
  jointly inhabiting `HasBallSupport` and `HasSmoothLogRatio`.
- `b2RawFormula_lt_b2Const`, `errata_b2RawPaper_lt_true`, `zError_drift_factor_lt_true`,
  `errata_zError_drift_factor`: counterexamples demonstrating the printed constant discrepancies
  in `algorithm.tex` and `mainProof.tex`.

## Source correspondence

- `mainProof.tex` (`\label{lem:approx}`, `\label{appss:pf}`, `\label{eq:constRelation}`,
  `\label{lem:zError}`), `algorithm.tex` (`\label{thm:main}`).

## Formalization notes

- In `algorithm.tex` (`\label{thm:main}`), the printed formulas `b1RawPaper`–`b4RawPaper` differ
  by constant factors from the expressions derived in `mainProof.tex`; in addition, the optimal
  step size $\alpha = 2^{2/3} T^{-2/3}$ satisfies $\alpha < 1$ for $T \ge 3$ (whereas $\alpha = 1$
  at $T = 2$).
- In `mainProof.tex` (`\label{lem:zError}`), the normalization tracking drift term carries an extra
  factor of $\alpha$, yielding $\alpha r L_z G$ in print instead of $r L_z G$.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform

public section

/-! ### Donsker–Varadhan Lower Bound and Approximation Error (`lem:approx`) -/

private lemma integrable_rfNet_of_ballSupport {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R) (θ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x ↦ rfNet w b θ x) P := by
  have := hsupp.isProbability_left
  refine Integrable.of_bound (continuous_rfNet_right w b θ).aestronglyMeasurable
    (2 * R * Real.sqrt m * ‖θ‖) ?_
  filter_upwards [ae_mem_closedBall_left hsupp] with x hx
  rw [Real.norm_eq_abs, rfNet_def]
  calc
    |inner ℝ (randomFeature w b x) θ|
      ≤ ‖randomFeature w b x‖ * ‖θ‖ := abs_real_inner_le_norm _ _
    _ ≤ 2 * R * Real.sqrt m * ‖θ‖ :=
        mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hx) (norm_nonneg θ)

/-- Donsker–Varadhan variational lower bound: for every parameter vector $\theta \in \mathbb{R}^m$,
$0 \le f(\theta) + D_{\mathrm{KL}}(\mathbb{P} \,\|\, \mathbb{Q})$. -/
theorem neg_klDiv_toReal_le_klObjective {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R ξ ρ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ)
    (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    (θ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ klObjective P Q w b θ + (InformationTheory.klDiv P Q).toReal := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have hf : Integrable (fun x ↦ rfNet w b θ x) P :=
    integrable_rfNet_of_ballSupport hsupp hR hw hb θ
  have hef : Integrable (fun y ↦ Real.exp (rfNet w b θ y)) Q :=
    integrable_exp_rfNet hsupp hR hw hb θ
  have hkl : InformationTheory.klDiv P Q ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hsmooth.ac hsmooth.integrable_llr
  have hdv := ProbabilityTheory.donskerVaradhan_integral_le hf hef hkl
  rw [klObjective_def]
  linarith

/-- Pointwise variational KL upper bound from uniform approximation on $\Omega$: if
$|\psi(x, \tilde{\theta}) - g(x)| \le \varepsilon$ on $\Omega$, then
$f(\tilde{\theta}) + D_{\mathrm{KL}}(\mathbb{P} \,\|\, \mathbb{Q}) \le 2\varepsilon$. The
positivity assumption on $(d\mathbb{P}/d\mathbb{Q}).\mathrm{toReal}$ guards Mathlib's totalized
$\log 0 = 0$ in `HasSmoothLogRatio.extends_logRatio`. -/
theorem klObjective_add_klDiv_le_of_sup_approx {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R ξ ρ ε : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ)
    (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θTilde : EuclideanSpace ℝ (Fin m)}
    (happrox : ∀ x ∈ Ω, |rfNet w b θTilde x - g x| ≤ ε) :
    klObjective P Q w b θTilde + (InformationTheory.klDiv P Q).toReal ≤ 2 * ε := by
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have hkl_eq : (InformationTheory.klDiv P Q).toReal = ∫ x, MeasureTheory.llr P Q x ∂P := by
    rw [InformationTheory.toReal_klDiv hsmooth.ac hsmooth.integrable_llr,
      probReal_univ, probReal_univ]
    ring
  have hΩ_P : ∀ᵐ x ∂P, x ∈ Ω := ae_iff.mpr hsupp.support_left
  have hg_ae_P : ∀ᵐ x ∂P, g x = MeasureTheory.llr P Q x + ξ := by
    filter_upwards [hΩ_P] with x hx
    rw [hsmooth.extends_logRatio x hx, MeasureTheory.llr_def]
  have hg_int_P : Integrable g P :=
    (hsmooth.integrable_llr.add (integrable_const ξ)).congr
      (by filter_upwards [hg_ae_P] with x hx; exact hx.symm)
  have hg_int_eq : ∫ x, g x ∂P = (InformationTheory.klDiv P Q).toReal + ξ := by
    rw [integral_congr_ae hg_ae_P,
      integral_add hsmooth.integrable_llr (integrable_const ξ),
      integral_const, probReal_univ, one_smul, hkl_eq]
  have hP_bound : -(∫ x, rfNet w b θTilde x ∂P) ≤
      -(InformationTheory.klDiv P Q).toReal - ξ + ε := by
    have hmono : ∫ x, (g x - ε) ∂P ≤ ∫ x, rfNet w b θTilde x ∂P := by
      refine integral_mono_ae (hg_int_P.sub (integrable_const ε))
        (integrable_rfNet_of_ballSupport hsupp hR hw hb θTilde) ?_
      filter_upwards [hΩ_P] with x hx
      have habs := abs_le.mp (happrox x hx)
      linarith
    rw [integral_sub hg_int_P (integrable_const ε), integral_const, probReal_univ, one_smul,
      hg_int_eq] at hmono
    linarith
  have hΩ_Q : ∀ᵐ y ∂Q, y ∈ Ω := ae_iff.mpr hsupp.support_right
  have hexp_ae_Q : ∀ᵐ y ∂Q,
      Real.exp (rfNet w b θTilde y) ≤ Real.exp (ξ + ε) * (P.rnDeriv Q y).toReal := by
    filter_upwards [hΩ_Q, hpos] with y hy hposy
    have habs := abs_le.mp (happrox y hy)
    have hle : rfNet w b θTilde y ≤ Real.log ((P.rnDeriv Q y).toReal) + (ξ + ε) := by
      have hg := hsmooth.extends_logRatio y hy
      linarith
    calc
      Real.exp (rfNet w b θTilde y)
        ≤ Real.exp (Real.log ((P.rnDeriv Q y).toReal) + (ξ + ε)) := Real.exp_le_exp.mpr hle
      _ = Real.exp (Real.log ((P.rnDeriv Q y).toReal)) * Real.exp (ξ + ε) := Real.exp_add _ _
      _ = (P.rnDeriv Q y).toReal * Real.exp (ξ + ε) := by rw [Real.exp_log hposy]
      _ = Real.exp (ξ + ε) * (P.rnDeriv Q y).toReal := by ring
  have hrn_int : Integrable (fun y ↦ (P.rnDeriv Q y).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have hQ_int_le : ∫ y, Real.exp (rfNet w b θTilde y) ∂Q ≤ Real.exp (ξ + ε) := by
    calc
      ∫ y, Real.exp (rfNet w b θTilde y) ∂Q
        ≤ ∫ y, Real.exp (ξ + ε) * (P.rnDeriv Q y).toReal ∂Q :=
          integral_mono_ae (integrable_exp_rfNet hsupp hR hw hb θTilde)
            (hrn_int.const_mul _) hexp_ae_Q
      _ = Real.exp (ξ + ε) * ∫ y, (P.rnDeriv Q y).toReal ∂Q := integral_const_mul _ _
      _ = Real.exp (ξ + ε) * P.real univ := by rw [Measure.integral_toReal_rnDeriv hsmooth.ac]
      _ = Real.exp (ξ + ε) := by rw [probReal_univ, mul_one]
  have hQ_pos : 0 < ∫ y, Real.exp (rfNet w b θTilde y) ∂Q := by
    have hlow : Real.exp (-(2 * R * Real.sqrt m * ‖θTilde‖)) ≤
        ∫ y, Real.exp (rfNet w b θTilde y) ∂Q := by
      calc
        Real.exp (-(2 * R * Real.sqrt m * ‖θTilde‖))
          = ∫ _y, Real.exp (-(2 * R * Real.sqrt m * ‖θTilde‖)) ∂Q := by simp
        _ ≤ ∫ y, Real.exp (rfNet w b θTilde y) ∂Q := by
            refine integral_mono_ae (integrable_const _)
              (integrable_exp_rfNet hsupp hR hw hb θTilde) ?_
            filter_upwards [ae_mem_closedBall_right hsupp] with y hy
            refine Real.exp_le_exp.mpr ?_
            have habs : |rfNet w b θTilde y| ≤ 2 * R * Real.sqrt m * ‖θTilde‖ := by
              rw [rfNet_def]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg _))
            linarith [(abs_le.mp habs).1]
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have hlog_bound : Real.log (∫ y, Real.exp (rfNet w b θTilde y) ∂Q) ≤ ξ + ε := by
    calc
      Real.log (∫ y, Real.exp (rfNet w b θTilde y) ∂Q)
        ≤ Real.log (Real.exp (ξ + ε)) := Real.log_le_log hQ_pos hQ_int_le
      _ = ξ + ε := Real.log_exp _
  rw [klObjective_def]
  linarith

/-- Optimal variational KL approximation bound (Lemma 13, `lem:approx`): if there exists
$\tilde{\theta} \in \Theta$ approximating $g$ uniformly within $\varepsilon$ on $\Omega$, then
$0 \le \inf_{\theta \in \Theta} f(\theta) + D_{\mathrm{KL}}(\mathbb{P} \,\|\, \mathbb{Q}) \le
2\varepsilon$. -/
theorem sInf_klObjective_add_klDiv_bounds {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R ξ ρ ε : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ)
    (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θTilde : EuclideanSpace ℝ (Fin m)}
    (hθTilde : θTilde ∈ paramBox m (paramBoundConst n R ρ))
    (happrox : ∀ x ∈ Ω, |rfNet w b θTilde x - g x| ≤ ε) :
    0 ≤ sInf (klObjective P Q w b '' paramBox m (paramBoundConst n R ρ)) +
          (InformationTheory.klDiv P Q).toReal ∧
      sInf (klObjective P Q w b '' paramBox m (paramBoundConst n R ρ)) +
          (InformationTheory.klDiv P Q).toReal ≤ 2 * ε := by
  have hC_nonneg : 0 ≤ paramBoundConst n R ρ := by
    rw [paramBoundConst_def]
    have h1 : 0 ≤ 2 * R + 4 + 3 * Real.sqrt n + 4 * R⁻¹ := by positivity
    have h2 : 0 ≤ 2 * sphereArea n / (2 * Real.pi) ^ n :=
      div_nonneg (mul_nonneg zero_le_two (sphereArea_pos n).le) (pow_nonneg (by positivity) n)
    exact mul_nonneg (mul_nonneg h1 h2) hρ
  obtain ⟨θStar, hθStar, hmin⟩ := exists_minimizer_klObjective hsupp hR hC_nonneg hw hb
  have hleast : IsLeast (klObjective P Q w b '' paramBox m (paramBoundConst n R ρ))
      (klObjective P Q w b θStar) :=
    ⟨⟨θStar, hθStar, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
  rw [hleast.csInf_eq]
  refine ⟨neg_klDiv_toReal_le_klObjective hsupp hsmooth hR hw hb θStar, ?_⟩
  have hle : klObjective P Q w b θStar ≤ klObjective P Q w b θTilde := hmin θTilde hθTilde
  have hub := klObjective_add_klDiv_le_of_sup_approx hsupp hsmooth hpos hR hw hb happrox
  linarith

/-! ### Constant Identities and Rate Optimization Algebra (`thm:main`) -/

/-- Exact product identity $L_F D_\Theta D_{\mathcal{Z}} = b_1$ for all $m \ge 1$. -/
theorem b1Const_eq_product {m : ℕ} (hm : 1 ≤ m) (R CΘ : ℝ) :
    lipF m R CΘ * diamTheta m CΘ * diamZ R CΘ = b1Const R CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  rw [lipF_def, diamTheta_def, diamZ_def, b1Const_def]
  have hexp : Real.exp (6 * R * CΘ) * Real.exp (2 * R * CΘ) = Real.exp (8 * R * CΘ) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    2 * R * Real.sqrt m * Real.exp (6 * R * CΘ) * (2 * CΘ / Real.sqrt m) * Real.exp (2 * R * CΘ)
      = 4 * R * CΘ * (Real.sqrt m / Real.sqrt m) *
          (Real.exp (6 * R * CΘ) * Real.exp (2 * R * CΘ)) := by ring
    _ = 4 * R * CΘ * Real.exp (8 * R * CΘ) := by
        rw [div_self hsqrt_ne, hexp, mul_one]

/-- Exact product identity $m \cdot (D_\Theta^2 / 2) = b_2$ for all $m \ge 1$. -/
theorem b2Const_eq_product {m : ℕ} (hm : 1 ≤ m) (CΘ : ℝ) :
    (m : ℝ) * ((diamTheta m CΘ) ^ 2 / 2) = b2Const CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [diamTheta_def, b2Const_def, div_pow, Real.sq_sqrt hm_pos.le]
  field_simp [hm_pos.ne']

/-- Exact splitting identity $L_F L_z D_\Theta G + G^2 / 2 = m \cdot b_3$ for all $m \ge 1$,
separating $b_3 = b_{3,1} + b_{3,2}$ into the normalization-drift piece
$b_{3,1} = 16 R^3 C_\Theta (e^{8 R C_\Theta} + e^{12 R C_\Theta})$ and the gradient-variance
piece $b_{3,2} = 2 R^2 (1 + e^{4 R C_\Theta})^2$. -/
theorem b3Const_eq_split {m : ℕ} (hm : 1 ≤ m) (R CΘ : ℝ) :
    lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ =
      (m : ℝ) * (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) ∧
    (gradBoundG m R CΘ) ^ 2 / 2 =
      (m : ℝ) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2) ∧
    lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ +
      (gradBoundG m R CΘ) ^ 2 / 2 = (m : ℝ) * b3Const R CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have h1 : lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ =
      (m : ℝ) * (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by
    rw [lipF_def, lipZ_def, diamTheta_def, gradBoundG_def]
    have hexp : Real.exp (6 * R * CΘ) * Real.exp (2 * R * CΘ) * (1 + Real.exp (4 * R * CΘ)) =
        Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ) := by
      rw [mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc
      2 * R * Real.sqrt m * Real.exp (6 * R * CΘ) *
          (2 * R * Real.sqrt m * Real.exp (2 * R * CΘ)) *
          (2 * CΘ / Real.sqrt m) *
          (2 * R * Real.sqrt m * (1 + Real.exp (4 * R * CΘ)))
        = (Real.sqrt m ^ 2) * (Real.sqrt m / Real.sqrt m) *
            (16 * R ^ 3 * CΘ *
              (Real.exp (6 * R * CΘ) * Real.exp (2 * R * CΘ) *
                (1 + Real.exp (4 * R * CΘ)))) := by ring
      _ = (m : ℝ) * (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by
          rw [Real.sq_sqrt hm_pos.le, div_self hsqrt_ne, hexp, mul_one]
  have h2 : (gradBoundG m R CΘ) ^ 2 / 2 =
      (m : ℝ) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2) := by
    rw [gradBoundG_def, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, b3Const_def]
  ring

/-- Exact product identity $\nu L_F D_\Theta = b_4$ for all $m \ge 1$. -/
theorem b4Const_eq_product {m : ℕ} (hm : 1 ≤ m) (R CΘ : ℝ) :
    varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ = b4Const R CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  rw [varBoundNu_def, lipF_def, diamTheta_def, b4Const_def]
  have hexp : Real.exp (2 * R * CΘ) * Real.exp (6 * R * CΘ) = Real.exp (8 * R * CΘ) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    Real.exp (2 * R * CΘ) * (2 * R * Real.sqrt m * Real.exp (6 * R * CΘ)) *
        (2 * CΘ / Real.sqrt m)
      = 4 * R * CΘ * (Real.sqrt m / Real.sqrt m) *
          (Real.exp (2 * R * CΘ) * Real.exp (6 * R * CΘ)) := by ring
    _ = 4 * R * CΘ * Real.exp (8 * R * CΘ) := by
        rw [div_self hsqrt_ne, hexp, mul_one]

/-- Positivity of the optimal step size $\alpha = 2^{2/3} T^{-2/3}$ for all $T \ge 1$. -/
theorem optAlpha_pos {T : ℕ} (hT : 1 ≤ T) : 0 < optAlpha T := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [optAlpha_def]
  positivity

/-- The optimal step size $\alpha = 2^{2/3} T^{-2/3}$ satisfies $\alpha \le 1$ for $T \ge 2$. -/
theorem optAlpha_le_one {T : ℕ} (hT : 2 ≤ T) : optAlpha T ≤ 1 := by
  have hT_ge : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  rw [optAlpha_def]
  have hpow : (T : ℝ) ^ (-(2 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_nonpos zero_lt_two hT_ge (by norm_num)
  calc
    (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(2 : ℝ) / 3)
      ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ ((2 : ℝ) / 3 + -(2 : ℝ) / 3) := (Real.rpow_add zero_lt_two _ _).symm
    _ = 1 := by norm_num

/-- Strict bound $\alpha = 2^{2/3} T^{-2/3} < 1$ for all $T \ge 3$ (whereas at $T = 2$,
$\alpha = 1$). -/
theorem optAlpha_lt_one {T : ℕ} (hT : 3 ≤ T) : optAlpha T < 1 := by
  have hT_gt : (2 : ℝ) < (T : ℝ) := by
    have : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  rw [optAlpha_def]
  have hpow : (T : ℝ) ^ (-(2 : ℝ) / 3) < (2 : ℝ) ^ (-(2 : ℝ) / 3) :=
    Real.rpow_lt_rpow_of_neg zero_lt_two hT_gt (by norm_num)
  calc
    (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(2 : ℝ) / 3)
      < (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(2 : ℝ) / 3) :=
        mul_lt_mul_of_pos_left hpow (by positivity)
    _ = (2 : ℝ) ^ ((2 : ℝ) / 3 + -(2 : ℝ) / 3) := (Real.rpow_add zero_lt_two _ _).symm
    _ = 1 := by norm_num

/-- Positivity of the optimal scaling parameter $r$ for $m \ge 1, T \ge 1, R > 0, C_\Theta > 0$. -/
theorem optR_pos {m T : ℕ} {R CΘ : ℝ}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hR : 0 < R) (hC : 0 < CΘ) :
    0 < optR m T R CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb2 : 0 < b2Const CΘ := by rw [b2Const_def]; positivity
  have hb3 : 0 < b3Const R CΘ := by rw [b3Const_def]; positivity
  rw [optR_def]
  positivity

/-- Exact algebraic simplification of the four-term optimization objective at
$\alpha = \text{optAlpha } T$ and $r = \text{optR } m \, T \, R \, C_\Theta$:
$\frac{b_1}{\alpha T} + \frac{b_2}{\alpha r T m} + \alpha r m b_3 + \sqrt{\alpha} b_4 =
\beta_1 T^{-1/3} + \beta_2 T^{-1/2}$. -/
theorem opt_rate_identity {m T : ℕ} {R CΘ : ℝ}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hR : 0 < R) (hC : 0 < CΘ) :
    b1Const R CΘ / (optAlpha T * (T : ℝ)) +
      b2Const CΘ / (optAlpha T * optR m T R CΘ * (T : ℝ) * (m : ℝ)) +
      optAlpha T * optR m T R CΘ * (m : ℝ) * b3Const R CΘ +
      Real.sqrt (optAlpha T) * b4Const R CΘ =
      beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
        beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1 : 0 < b1Const R CΘ := by rw [b1Const_def]; positivity
  have hb2 : 0 < b2Const CΘ := by rw [b2Const_def]; positivity
  have hb3 : 0 < b3Const R CΘ := by rw [b3Const_def]; positivity
  have hαT : optAlpha T * (T : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [optAlpha_def, mul_assoc]
    congr 1
    calc
      (T : ℝ) ^ (-(2 : ℝ) / 3) * (T : ℝ)
        = (T : ℝ) ^ (-(2 : ℝ) / 3) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ (-(2 : ℝ) / 3 + 1) := (Real.rpow_add hT_pos _ _).symm
      _ = (T : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
  have hterm1 : b1Const R CΘ / (optAlpha T * (T : ℝ)) =
      (2 : ℝ) ^ (-(2 : ℝ) / 3) * b1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hαT, div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hT_pos.le]
    ring_nf
  have hsqrt_α : Real.sqrt (optAlpha T) =
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [optAlpha_def, Real.sqrt_eq_rpow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hT_pos.le]
    norm_num
  have hpair14 : b1Const R CΘ / (optAlpha T * (T : ℝ)) +
      Real.sqrt (optAlpha T) * b4Const R CΘ =
      beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    have heq : b4Const R CΘ = b1Const R CΘ := by rw [b4Const_def, b1Const_def]
    rw [hterm1, hsqrt_α, beta1Const_def, heq,
      mul_assoc _ ((b1Const R CΘ) ^ ((1 : ℝ) / 3)), ← Real.rpow_add hb1]
    norm_num
    ring
  have hαrm : optAlpha T * optR m T R CΘ * (m : ℝ) =
      (T : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (b2Const CΘ / b3Const R CΘ) := by
    rw [optAlpha_def, optR_def]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add zero_lt_two]
      norm_num
    have hT_pow : (T : ℝ) ^ (-(2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 6) =
        (T : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hT_pos]
      norm_num
    calc
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(2 : ℝ) / 3) *
          ((T : ℝ) ^ ((1 : ℝ) / 6) / (m : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) *
            Real.sqrt (b2Const CΘ / b3Const R CΘ)) * (m : ℝ)
        = ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(2 : ℝ) / 3)) *
            ((T : ℝ) ^ (-(2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 6)) *
            ((m : ℝ) / (m : ℝ)) * Real.sqrt (b2Const CΘ / b3Const R CΘ) := by ring
      _ = (T : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (b2Const CΘ / b3Const R CΘ) := by
          rw [h2, hT_pow, div_self hm_pos.ne', one_mul, mul_one]
  have hsqrt_mul : Real.sqrt (b2Const CΘ / b3Const R CΘ) * b3Const R CΘ =
      Real.sqrt (b2Const CΘ * b3Const R CΘ) := by
    calc
      Real.sqrt (b2Const CΘ / b3Const R CΘ) * b3Const R CΘ
        = Real.sqrt (b2Const CΘ / b3Const R CΘ) * Real.sqrt (b3Const R CΘ ^ 2) := by
          rw [Real.sqrt_sq hb3.le]
      _ = Real.sqrt (b2Const CΘ / b3Const R CΘ * b3Const R CΘ ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (b2Const CΘ * b3Const R CΘ) := by
          congr 1
          field_simp [hb3.ne']
  have hsqrt_div : b2Const CΘ / Real.sqrt (b2Const CΘ / b3Const R CΘ) =
      Real.sqrt (b2Const CΘ * b3Const R CΘ) := by
    calc
      b2Const CΘ / Real.sqrt (b2Const CΘ / b3Const R CΘ)
        = Real.sqrt (b2Const CΘ ^ 2) / Real.sqrt (b2Const CΘ / b3Const R CΘ) := by
          rw [Real.sqrt_sq hb2.le]
      _ = Real.sqrt (b2Const CΘ ^ 2 / (b2Const CΘ / b3Const R CΘ)) :=
          (Real.sqrt_div (sq_nonneg _) _).symm
      _ = Real.sqrt (b2Const CΘ * b3Const R CΘ) := by
          congr 1
          field_simp [hb2.ne', hb3.ne']
  have hterm3 : optAlpha T * optR m T R CΘ * (m : ℝ) * b3Const R CΘ =
      Real.sqrt (b2Const CΘ * b3Const R CΘ) * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hαrm, mul_assoc, hsqrt_mul, mul_comm]
  have hterm2 : b2Const CΘ / (optAlpha T * optR m T R CΘ * (T : ℝ) * (m : ℝ)) =
      Real.sqrt (b2Const CΘ * b3Const R CΘ) * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hden : optAlpha T * optR m T R CΘ * (T : ℝ) * (m : ℝ) =
        (T : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt (b2Const CΘ / b3Const R CΘ) := by
      calc
        optAlpha T * optR m T R CΘ * (T : ℝ) * (m : ℝ)
          = (optAlpha T * optR m T R CΘ * (m : ℝ)) * (T : ℝ) := by ring
        _ = (T : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (b2Const CΘ / b3Const R CΘ) *
              (T : ℝ) ^ (1 : ℝ) := by rw [hαrm, Real.rpow_one]
        _ = ((T : ℝ) ^ (-(1 : ℝ) / 2) * (T : ℝ) ^ (1 : ℝ)) *
              Real.sqrt (b2Const CΘ / b3Const R CΘ) := by ring
        _ = (T : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt (b2Const CΘ / b3Const R CΘ) := by
            rw [← Real.rpow_add hT_pos]
            norm_num
    rw [hden, div_mul_eq_div_div, div_right_comm, hsqrt_div,
      div_eq_mul_inv, ← Real.rpow_neg hT_pos.le]
    ring_nf
  have hpair23 : b2Const CΘ / (optAlpha T * optR m T R CΘ * (T : ℝ) * (m : ℝ)) +
      optAlpha T * optR m T R CΘ * (m : ℝ) * b3Const R CΘ =
      beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hterm2, hterm3, beta2Const_def]
    ring
  linarith

/-- Rate identity incorporating the corrected normalization-tracking drift splitting
$b_3 = b_{3,1} + b_{3,2}$: substituting $\alpha = \text{optAlpha } T$ and
$r = \text{optR } m \, T \, R \, C_\Theta$ gives $\beta_1 T^{-1/3} + \beta_2 T^{-1/2}$ plus the
residual drift $(1 - \alpha) r m b_{3,1} = O(T^{1/6})$. -/
theorem opt_rate_with_drift_identity {m T : ℕ} {R CΘ : ℝ}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hR : 0 < R) (hC : 0 < CΘ) :
    b1Const R CΘ / (optAlpha T * (T : ℝ)) +
      b2Const CΘ / (optAlpha T * optR m T R CΘ * (T : ℝ) * (m : ℝ)) +
      optR m T R CΘ * (m : ℝ) *
        (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) +
      optAlpha T * optR m T R CΘ * (m : ℝ) *
        (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2) +
      Real.sqrt (optAlpha T) * b4Const R CΘ =
      beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
        beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) +
        (1 - optAlpha T) * optR m T R CΘ * (m : ℝ) *
          (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by
  have hid := opt_rate_identity hm hT hR hC
  have hb3 : b3Const R CΘ =
      16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
        2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2 := b3Const_def R CΘ
  rw [hb3] at hid
  linarith

/-- End-to-end two-sided expected KL estimation error bound at the analytical step size
$\alpha = \text{optAlpha } T$ and scaling $r = \text{optR } m \, T \, R \, C_\Theta$ for $T \ge 3$
(`thm:main` combined with the corrected `lem:zError` drift term). -/
theorem expected_klObjective_algAvgTheta_opt_rate_le {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R ξ ρ ε : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ)
    (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hm : 1 ≤ m) (hT : 3 ≤ T) (hR : 0 < R) (hρ : 0 < ρ)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hb : ∀ i, |b i| ≤ R)
    {θ₀ θTilde : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ))
    (hθTilde : θTilde ∈ paramBox m (paramBoundConst n R ρ))
    (happrox : ∀ x ∈ Ω, |rfNet w b θTilde x - g x| ≤ ε) :
    let CΘ := paramBoundConst n R ρ
    let α := optAlpha T
    let r := optR m T R CΘ
    0 ≤ (∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) +
          (InformationTheory.klDiv P Q).toReal ∧
      (∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) +
          (InformationTheory.klDiv P Q).toReal ≤
        2 * ε + beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
          beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) +
          (1 - α) * r * (m : ℝ) *
            (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by
  intro CΘ α r
  have := hsupp.isProbability_left
  have := hsupp.isProbability_right
  have : IsProbabilityMeasure (trajMeasure P Q) := by
    rw [trajMeasure_def]; infer_instance
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < CΘ := paramBoundConst_pos hR hρ
  have hα0 : 0 < α := optAlpha_pos (by omega)
  have hα1 : α < 1 := optAlpha_lt_one hT
  have hr_pos : 0 < r := optR_pos hm (by omega) hR hC_pos
  have hopt := expected_klObjective_algAvgTheta_sub_sInf_le (T := T)
    hsupp hm (by omega) hR.le hC_pos.le hα0 hα1 hr_pos hw hb hθ₀ hz₀
  have happrox_bd := sInf_klObjective_add_klDiv_bounds
    hsupp hsmooth hpos hR.le hρ.le hw hb hθTilde happrox
  have hb1 := b1Const_eq_product hm R CΘ
  have hb2 := b2Const_eq_product hm CΘ
  obtain ⟨hb3_1, hb3_2, _⟩ := b3Const_eq_split hm R CΘ
  have hb4 := b4Const_eq_product hm R CΘ
  have hrate := opt_rate_with_drift_identity hm (by omega : 1 ≤ T) hR hC_pos
  have hterm1 : (lipF m R CΘ * diamTheta m CΘ * diamZ R CΘ) / (α * (T : ℝ)) =
      b1Const R CΘ / (α * (T : ℝ)) := by rw [hb1]
  have hterm2 : (diamTheta m CΘ) ^ 2 / (2 * α * r * (T : ℝ)) =
      b2Const CΘ / (α * r * (T : ℝ) * (m : ℝ)) := by
    rw [← hb2]
    field_simp [hm_pos.ne', hα0.ne', hr_pos.ne', hT_pos.ne']
  have hterm3 : r * lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ =
      r * (m : ℝ) * (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by
    calc
      r * lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ
        = r * (lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ) := by ring
      _ = r * ((m : ℝ) *
            (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)))) := by rw [hb3_1]
      _ = r * (m : ℝ) *
            (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by ring
  have hterm4 : α * r * ((gradBoundG m R CΘ) ^ 2 / 2) =
      α * r * (m : ℝ) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2) := by
    rw [hb3_2]
    ring
  have hterm5 : Real.sqrt α * varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ =
      Real.sqrt α * b4Const R CΘ := by
    calc
      Real.sqrt α * varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ
        = Real.sqrt α * (varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ) := by ring
      _ = Real.sqrt α * b4Const R CΘ := by rw [hb4]
  refine ⟨?_, ?_⟩
  · have hsum_nonneg : 0 ≤ (∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T)
          ∂(trajMeasure P Q)) - sInf (klObjective P Q w b '' paramBox m CΘ) +
        (sInf (klObjective P Q w b '' paramBox m CΘ) + (InformationTheory.klDiv P Q).toReal) := by
      have havg_mem : ∀ᵐ ζ ∂(trajMeasure P Q),
          algAvgTheta CΘ α r w b θ₀ z₀ ζ T ∈ paramBox m CΘ := by
        filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
        rw [algAvgTheta_def, Finset.smul_sum]
        have hsum_w : ∑ _k ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
          simp [mul_inv_cancel₀ hT_pos.ne']
        exact (convex_paramBox m CΘ).sum_mem
          (z := fun k ↦ (algIter CΘ α r w b θ₀ z₀ ζ k).1)
          (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w
          (fun k _ ↦ (algIter_mem_invariantSet
            hm hR.le hC_pos.le hα0.le hα1.le hw hb hθ₀ hz₀ hζ k).1)
      have hleast_int : sInf (klObjective P Q w b '' paramBox m CΘ) ≤
          ∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q) := by
        obtain ⟨θStar, hθStar, hmin⟩ := exists_minimizer_klObjective hsupp hR.le hC_pos.le hw hb
        have hleast : IsLeast (klObjective P Q w b '' paramBox m CΘ)
            (klObjective P Q w b θStar) :=
          ⟨⟨θStar, hθStar, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
        rw [hleast.csInf_eq]
        have hint : Integrable
            (fun ζ ↦ klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T))
            (trajMeasure P Q) := by
          have hmeas : Measurable
              (fun ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                algAvgTheta CΘ α r w b θ₀ z₀ ζ T) := by
            simp only [algAvgTheta_def]
            exact (Finset.measurable_sum _ fun k _ ↦
              (measurable_algIter CΘ α r w b θ₀ z₀ k).fst).const_smul (T : ℝ)⁻¹
          refine Integrable.of_bound
            ((continuous_klObjective hsupp hR.le hw hb).measurable.comp hmeas).aestronglyMeasurable
            (2 * R * CΘ + 2 * R * CΘ) ?_
          filter_upwards [havg_mem] with ζ hζm
          rw [Real.norm_eq_abs, klObjective_def, ← zStar_def]
          have h1 : |∫ x, rfNet w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) x ∂P| ≤ 2 * R * CΘ := by
            calc
              |∫ x, rfNet w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) x ∂P|
                ≤ ∫ x, |rfNet w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) x| ∂P :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _x, 2 * R * CΘ ∂P :=
                  integral_mono_ae
                    (integrable_rfNet_of_ballSupport hsupp hR.le hw hb _).abs
                    (integrable_const _) (by
                      filter_upwards [ae_mem_closedBall_left hsupp] with x hx
                      exact abs_rfNet_le hm hR.le hC_pos.le hw hb hx hζm)
              _ = 2 * R * CΘ := by simp
          have h2 : |Real.log (zStar Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T))| ≤
              2 * R * CΘ := by
            have hz_mem := zStar_mem_zInterval hsupp hm hR.le hC_pos.le hw hb hζm
            rw [zInterval_def, mem_Icc] at hz_mem
            rw [abs_le]
            constructor
            · have hlog := Real.log_le_log (Real.exp_pos _) hz_mem.1
              rw [Real.log_exp] at hlog
              linarith
            · have hpos_z : 0 < zStar Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) :=
                lt_of_lt_of_le (Real.exp_pos _) hz_mem.1
              have hlog := Real.log_le_log hpos_z hz_mem.2
              rwa [Real.log_exp] at hlog
          exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add h1 h2)
        calc
          klObjective P Q w b θStar
            = ∫ _ζ, klObjective P Q w b θStar ∂(trajMeasure P Q) := by simp
          _ ≤ ∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q) :=
              integral_mono_ae (integrable_const _) hint (by
                filter_upwards [havg_mem] with ζ hζm
                exact hmin _ hζm)
      linarith [happrox_bd.1]
    linarith
  · rw [hterm1, hterm2, hterm3, hterm4, hterm5] at hopt
    have happrox2 := happrox_bd.2
    change sInf (klObjective P Q w b '' paramBox m CΘ) +
        (InformationTheory.klDiv P Q).toReal ≤ 2 * ε at happrox2
    dsimp only [α, r] at hopt hrate ⊢
    linarith

/-! ### Non-Vacuity Witness and Source Discrepancy Counterexamples -/

/-- Non-vacuity witness: in dimension $n = 1$, taking $R = 1$, $\mathbb{P} = \mathbb{Q}$ to be the
normalized Lebesgue measure $\frac{1}{2}\mathrm{vol}|_{B_1}$ on the closed unit ball $B_1$,
$\Omega = \{x \in B_1 \mid (d\mathbb{Q}/d\mathbb{Q})(x) = 1\}$, $\xi = 0$, $g = 0$, and $\rho = 1$
jointly inhabits `HasBallSupport` and `HasSmoothLogRatio` with positive Radon–Nikodym derivative. -/
theorem exists_ballSupport_smoothLogRatio_witness :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1)))
      (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (R ξ : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) (ρ : ℝ),
      0 < R ∧ 0 < ρ ∧
        HasBallSupport P Q Ω R ∧
        HasSmoothLogRatio P Q Ω ξ g ρ ∧
        (∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal) := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_vol : volume B = ENNReal.ofReal 2 := by
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_one, ENNReal.ofReal_one, one_mul, pow_one]
    congr 1
    have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [hgamma]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [hpi.ne']
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := ENNReal.ofReal (1 / 2) • volume.restrict B
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, smul_apply, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
      hB_vol, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ B | Q.rnDeriv Q x = 1}
  have hΩ_meas : MeasurableSet Ω :=
    hB_meas.inter ((Measure.measurable_rnDeriv Q Q) (measurableSet_singleton 1))
  have hQ_compl : Q Ωᶜ = 0 := by
    have hsub : Ωᶜ ⊆ Bᶜ ∪ {x | Q.rnDeriv Q x ≠ 1} := by
      intro x hx
      simp only [Ω, mem_compl_iff, mem_ofPred_eq, not_and] at hx
      by_cases hxB : x ∈ B
      · exact Or.inr (hx hxB)
      · exact Or.inl hxB
    have hB_compl : Q Bᶜ = 0 := by
      simp [Q, Measure.restrict_apply hB_meas.compl]
    have hrn_compl : Q {x | Q.rnDeriv Q x ≠ 1} = 0 :=
      ae_iff.mp (Measure.rnDeriv_self Q)
    exact measure_mono_null hsub (measure_union_null hB_compl hrn_compl)
  refine ⟨Q, Q, Ω, 1, 0, fun _ ↦ 0, 1, zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · exact
      { isProbability_left := hQ_prob
        isProbability_right := hQ_prob
        subset_closedBall := fun _ hx ↦ hx.1
        measurableSet_domain := hΩ_meas
        support_left := hQ_compl
        support_right := hQ_compl }
  · refine
      { ac := Measure.AbsolutelyContinuous.rfl
        integrable_llr := (integrable_zero _ _ Q).congr (MeasureTheory.llr_self Q).symm
        smooth_bound := ?_
        extends_logRatio := fun x hx ↦ ?_ }
    · rw [fourierSmoothnessNormReal_def, fourierSmoothnessNorm_def]
      have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ) : ℂ)) = 0 := by
        ext x; simp
      rw [hzero]
      have hf0 : (𝓕 (0 : EuclideanSpace ℝ (Fin 1) → ℂ)) = 0 := by
        ext ω
        simp [Real.fourier_eq]
      rw [hf0]
      simp
    · simp only [hx.2, ENNReal.toReal_one, Real.log_one, add_zero]
  · filter_upwards [Measure.rnDeriv_self Q] with y hy
    simp [hy]

/-- Errata counterexample 1 (`algorithm.tex` `\label{thm:main}`): for every $C_\Theta \ne 0$, the
raw printed formula $C_\Theta^2 / 2$ for $b_2$ is strictly smaller than the exact value
$b_2 = \frac{1}{2} m D_\Theta^2 = 2 C_\Theta^2$. -/
theorem b2RawFormula_lt_b2Const {CΘ : ℝ} (hC : CΘ ≠ 0) :
    CΘ ^ 2 / 2 < b2Const CΘ := by
  have hsq : 0 < CΘ ^ 2 := sq_pos_of_ne_zero hC
  rw [b2Const_def]
  linarith

/-- Concrete numerical instance of `b2RawFormula_lt_b2Const` at $C_\Theta = 1$:
$1^2 / 2 = 1/2 < 2 = b_2(1)$. -/
theorem errata_b2RawPaper_lt_true : (1 : ℝ) ^ 2 / 2 < b2Const 1 :=
  b2RawFormula_lt_b2Const one_ne_zero

/-- Errata counterexample 2 (`mainProof.tex` `\label{lem:zError}`): for all $\alpha < 1$,
$r > 0$, $m \ge 1$, and $R > 0$, the printed drift bound $\alpha r L_z G$ is strictly smaller than
the true drift bound $r L_z G$ after summing the geometric series
$\sum_{i=0}^{k-1} (1 - \alpha)^{k - 1 - i}$. -/
theorem zError_drift_factor_lt_true {m : ℕ} {α r R CΘ : ℝ}
    (hα1 : α < 1) (hr : 0 < r) (hm : 1 ≤ m) (hR : 0 < R) :
    α * r * lipZ m R CΘ * gradBoundG m R CΘ < r * lipZ m R CΘ * gradBoundG m R CΘ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLz : 0 < lipZ m R CΘ := by rw [lipZ_def]; positivity
  have hG : 0 < gradBoundG m R CΘ := by rw [gradBoundG_def]; positivity
  have hprod : 0 < r * lipZ m R CΘ * gradBoundG m R CΘ := by positivity
  calc
    α * r * lipZ m R CΘ * gradBoundG m R CΘ
      = α * (r * lipZ m R CΘ * gradBoundG m R CΘ) := by ring
    _ < 1 * (r * lipZ m R CΘ * gradBoundG m R CΘ) := mul_lt_mul_of_pos_right hα1 hprod
    _ = r * lipZ m R CΘ * gradBoundG m R CΘ := one_mul _

/-- Concrete numerical instance of `zError_drift_factor_lt_true` at $\alpha = 1/2$, $r = 1$,
$m = 1$, $R = 1$, $C_\Theta = 1$. -/
theorem errata_zError_drift_factor :
    (1 / 2 : ℝ) * 1 * lipZ 1 1 1 * gradBoundG 1 1 1 <
      1 * lipZ 1 1 1 * gradBoundG 1 1 1 :=
  zError_drift_factor_lt_true (by norm_num) zero_lt_one le_rfl zero_lt_one

end

end Papers.arxiv_2510_05386
