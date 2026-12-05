module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "On the Modified Eguchi-Oki-Matsumura System", arXiv:2511.14690 (v1),
   https://arxiv.org/abs/2511.14690. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14690.ParametricDependence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concentration Positivity, Sign Tables, and Viscosity Extrema

Formalizes Section 3 (Equations (3.21)–(3.26) and Table 1), Section 4 (Equations (4.1)–(4.4)
and Table 2), Appendix 2 (Equations (A2.1)–(A2.11)), and Appendix 3 (Equations (A3.1)–(A3.2))
of P. O. Mchedlov-Petrosyan and L. N. Davydov, *On the Modified Eguchi-Oki-Matsumura System*
(`arXiv:2511.14690v1`):

## Main declarations

- `cubicPolyP3`, `cubicDerivExtremaOne`, `cubicDerivExtremaTwo`: cubic positivity polynomial
  `P_3(y)` `(A2.2)` and its critical points `\tilde{y}_{1,2}` `(A2.4)`.
- `cubicPolyP3_pos_of_one_le`, `cubicPolyP3_pos_on_Ici_three_halves_of_bound`,
  `cubicPolyP3_no_roots_ge_one`: Appendix 2 positivity analysis via the sum-of-squares
  identity `P_3(y) = y^2(y - 1) + (a/D) y^2 + (b/D)(y - 2)^2`, showing `P_3(y) > 0` (and hence
  `P_3(y) ≠ 0`) for all `y \ge 1` whenever `a, b, D > 0`.
- `concentration_positivity_iff`, `gamma_neg_one_sided_positivity_counterexample`: exact
  characterization of uniform positivity `u(z) > 0` (`\beta > 0` and `\beta^2 > (y - 1)b` for
  both signs of `\gamma`) and counterexample for the one-sided `\gamma < 0` condition `(3.21)`.
- `table1_sign_classification`, `table2_kink_classification`: sign classification of `\beta`,
  `\gamma`, `\kappa`, `\sigma` (Table 1) and kink / anti-kink classification of `u` and `v`
  (Table 2).
- `viscosityExtremaOne`, `viscosityExtremaTwo`, `appendix3_viscosity_maximum`,
  `sigmaSqOfY_strictMono_in_D`: Appendix 3 viscosity maximum `\bar{y}_2 = 3/2 + \sqrt{3}/2`,
  threshold `(4.4)`, and monotonicity of `\sigma^2` in `D`.
- `exists_positive_travelingWave_solution`, `concrete_nonvacuous_regime_witness`: end-to-end
  existence and non-vacuity witness for positive traveling-wave solutions on `[3/2, y_2)`.

## Source correspondence

- `Modified_Eguchi_Mchedlov.tex`, Section 3 (`\label{s3}`,
  Equations `\eqref{3.21}`–`\eqref{3.26}`, Table 1), Section 4 (`\label{s4}`, Equations
  `\eqref{4.1}`–`\eqref{4.4}`, Table 2), Appendix 2 (`\label{Sec:A2}`), and Appendix 3
  (`\label{Sec:A3}`).

## Formalization notes

- In Section 3 (`\eqref{3.21}` and Table 1), checking only `\gamma v_1 + \beta > 0` controls the
  `v \to v_1` asymptote; for `\gamma < 0`, since `v_1 < v_2`, the minimum of `u = \gamma v + \beta`
  is `\gamma v_2 + \beta = (\beta + \gamma \sqrt{\Delta})/(\gamma^2 + 1)`, so uniform positivity
  `u(z) > 0` on `ℝ` requires `\beta > 0` and `\beta^2 > (y - 1) b` (`\eqref{3.22}`) for
  `\gamma < 0` as well as `\gamma > 0`.
- In Section 3 (`\eqref{3.23}`–`\eqref{3.24}`) and Appendix 2 (`\eqref{A2.10}`), the cubic
  `P_3(y)` admits the exact decomposition
  `P_3(y) = y^2(y - 1) + (a/D) y^2 + (b/D)(y - 2)^2 > 0` for all `y \ge 1` whenever
  `a, b, D > 0`, so `P_3(y)` has no real roots in `[3/2, y_2)` and `\eqref{3.22}` holds on the
  entire interval `[3/2, y_2)` without needing the upper bound `15D/4 + 3a > b`.
-/

namespace Papers.arxiv_2511_14690

public section

/-- Cubic polynomial `P_3(y) = y^3 + \frac{a + b - D}{D} y^2 - \frac{4b}{D} y + \frac{4b}{D}`
in Equation `(A2.2)`. -/
@[expose] noncomputable def cubicPolyP3 (a b D y : ℝ) : ℝ :=
  y ^ 3 + (a + b - D) / D * y ^ 2 - 4 * b / D * y + 4 * b / D

lemma cubicPolyP3_def (a b D y : ℝ) :
    cubicPolyP3 a b D y = y ^ 3 + (a + b - D) / D * y ^ 2 - 4 * b / D * y + 4 * b / D := rfl

/-- Smaller critical point `\tilde{y}_1` of `P_3(y)` in Equation `(A2.4)`. -/
@[expose] noncomputable def cubicDerivExtremaOne (a b D : ℝ) : ℝ :=
  -(a + b - D) / (3 * D) - Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (3 * D)

lemma cubicDerivExtremaOne_def (a b D : ℝ) :
    cubicDerivExtremaOne a b D =
      -(a + b - D) / (3 * D) - Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (3 * D) := rfl

/-- Larger critical point `\tilde{y}_2` of `P_3(y)` in Equation `(A2.4)`. -/
@[expose] noncomputable def cubicDerivExtremaTwo (a b D : ℝ) : ℝ :=
  -(a + b - D) / (3 * D) + Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (3 * D)

lemma cubicDerivExtremaTwo_def (a b D : ℝ) :
    cubicDerivExtremaTwo a b D =
      -(a + b - D) / (3 * D) + Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (3 * D) := rfl

/-- Polynomial relation `P_3(y) - y P_2(y) = \frac{b}{D}(4 - y)` in Equation `(A2.6)`. -/
theorem cubicPolyP3_sub_mul_quadPolyP2 {a b D : ℝ} (hD : D ≠ 0) (y : ℝ) :
    cubicPolyP3 a b D y - y * quadPolyP2 a b D y = b / D * (4 - y) := by
  rw [cubicPolyP3_def, quadPolyP2_def]
  field_simp
  ring

/-- Values of `P_3` at the roots `y_{1,2}` of `P_2` satisfy `P_3(y_1) > P_3(y_2) > 0` `(A2.7)`. -/
theorem cubicPolyP3_at_quadRoots {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) :
    0 < cubicPolyP3 a b D (yRootTwo a b D) ∧
    cubicPolyP3 a b D (yRootTwo a b D) < cubicPolyP3 a b D (yRootOne a b D) := by
  have hD' : D ≠ 0 := hD.ne'
  rcases quadPolyP2_factor_and_roots hD hb (yRootOne a b D) with ⟨hfac1, hlt, _⟩
  rcases quadPolyP2_factor_and_roots hD hb (yRootTwo a b D) with ⟨hfac2, _, _⟩
  have hp2_1 : quadPolyP2 a b D (yRootOne a b D) = 0 := by rw [hfac1]; ring
  have hp2_2 : quadPolyP2 a b D (yRootTwo a b D) = 0 := by rw [hfac2]; ring
  have h3_1 : cubicPolyP3 a b D (yRootOne a b D) = b / D * (4 - yRootOne a b D) := by
    have h := cubicPolyP3_sub_mul_quadPolyP2 (a := a) (b := b) hD' (yRootOne a b D)
    rw [hp2_1, mul_zero, sub_zero] at h
    exact h
  have h3_2 : cubicPolyP3 a b D (yRootTwo a b D) = b / D * (4 - yRootTwo a b D) := by
    have h := cubicPolyP3_sub_mul_quadPolyP2 (a := a) (b := b) hD' (yRootTwo a b D)
    rw [hp2_2, mul_zero, sub_zero] at h
    exact h
  have hy2_lt4 := (appendix1_interval_bounds ha hb hD).1
  rw [h3_1, h3_2]
  have hbd : 0 < b / D := div_pos hb hD
  refine ⟨mul_pos hbd (by linarith), ?_⟩
  exact mul_lt_mul_of_pos_left (by linarith) hbd

/-- Comparison `\tilde{y}_2 < y_2` in Equation `(A2.5)`. -/
theorem cubicDerivExtremaTwo_lt_yRootTwo {a b D : ℝ} (hb : 0 < b) (hD : 0 < D) :
    cubicDerivExtremaTwo a b D < yRootTwo a b D := by
  have hdisc_pos : 0 < (a + b - D) ^ 2 + 12 * b * D := by
    have hsq : 0 ≤ (a + b - D) ^ 2 := sq_nonneg _
    positivity
  have hlt : a + b - D < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) := by
    calc a + b - D ≤ |a + b - D| := le_abs_self _
      _ = Real.sqrt ((a + b - D) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hb hD])
  have hdiff : yRootTwo a b D - cubicDerivExtremaTwo a b D =
      (Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) - (a + b - D)) / (6 * D) := by
    rw [yRootTwo_def, cubicDerivExtremaTwo_def]
    have hD' : D ≠ 0 := hD.ne'
    field_simp
    ring
  have hpos : 0 < yRootTwo a b D - cubicDerivExtremaTwo a b D := by
    rw [hdiff]
    exact div_pos (by linarith) (by positivity)
  linarith

/-- Derivative formula for `P_3(y)` and evaluations at `y = 3/2` in `(A2.8)`–`(A2.9)`. -/
theorem hasDerivAt_cubicPolyP3_and_eval_three_halves {a b D : ℝ} (hD : D ≠ 0) (y : ℝ) :
    HasDerivAt (cubicPolyP3 a b D)
      (3 * y ^ 2 + 2 * ((a + b - D) / D) * y - 4 * b / D) y ∧
    cubicPolyP3 a b D (3 / 2) = (9 * D + 18 * a + 2 * b) / (8 * D) ∧
    deriv (cubicPolyP3 a b D) (3 / 2) = ((15 / 4 : ℝ) * D + 3 * a - b) / D := by
  have hd : HasDerivAt (cubicPolyP3 a b D)
      (3 * y ^ 2 + 2 * ((a + b - D) / D) * y - 4 * b / D) y := by
    have h1 := (((hasDerivAt_pow 3 y).add ((hasDerivAt_pow 2 y).const_mul ((a + b - D) / D))).sub
      ((hasDerivAt_id y).const_mul (4 * b / D))).add_const (4 * b / D)
    convert h1 using 1
    · ext ζ
      simp [cubicPolyP3_def]
    · norm_num
      ring
  refine ⟨hd, ?_, ?_⟩
  · rw [cubicPolyP3_def]
    field_simp
    ring
  · have hd32 : HasDerivAt (cubicPolyP3 a b D)
        (3 * (3 / 2 : ℝ) ^ 2 + 2 * ((a + b - D) / D) * (3 / 2 : ℝ) - 4 * b / D) (3 / 2) := by
      have h1 := (((hasDerivAt_pow 3 (3 / 2 : ℝ)).add
        ((hasDerivAt_pow 2 (3 / 2 : ℝ)).const_mul ((a + b - D) / D))).sub
        ((hasDerivAt_id (3 / 2 : ℝ)).const_mul (4 * b / D))).add_const (4 * b / D)
      convert h1 using 1
      · ext ζ
        simp [cubicPolyP3_def]
      · norm_num
        ring
    rw [hd32.deriv]
    field_simp
    ring

/-- Equivalence `(A2.1)`–`(A2.2)` between `\beta^2 > (y - 1) b` (resp. `<`) and `P_3(y) > 0`
(resp. `< 0`) for `y < 4`. -/
theorem betaSq_cmp_gammaSq_mul_b_iff_cubicPolyP3
    {a b D gamma beta y : ℝ}
    (hD : 0 < D) (hy_hi : y < 4)
    (hy_eq : gamma ^ 2 + 1 = y) (hbeta_sq : beta ^ 2 = betaSqOfY a b D y) :
    (gamma ^ 2 * b < beta ^ 2 ↔ 0 < cubicPolyP3 a b D y) ∧
    (beta ^ 2 < gamma ^ 2 * b ↔ cubicPolyP3 a b D y < 0) := by
  have h4y_pos : 0 < 4 - y := by linarith
  have hD' : D ≠ 0 := hD.ne'
  have h4y' : 4 - y ≠ 0 := h4y_pos.ne'
  have hg2 : gamma ^ 2 = y - 1 := by linarith
  have hdiff : beta ^ 2 - gamma ^ 2 * b = D / (4 - y) * cubicPolyP3 a b D y := by
    rw [hbeta_sq, betaSqOfY_def, hg2, cubicPolyP3_def]
    field_simp
    ring
  have hcoeff_pos : 0 < D / (4 - y) := div_pos hD h4y_pos
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

/-- Exact sum-of-squares decomposition
`P_3(y) = y^2(y - 1) + \frac{a}{D} y^2 + \frac{b}{D}(y - 2)^2`, showing `P_3(y) > 0` for all
`y \ge 1` whenever `a, b, D > 0` (so `(3.22)` holds on the entire interval `[3/2, y_2)` without
needing an upper bound on `b`). -/
theorem cubicPolyP3_pos_of_one_le
    {a b D y : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hy : 1 ≤ y) :
    0 < cubicPolyP3 a b D y := by
  have hD' : D ≠ 0 := hD.ne'
  have hdecomp : cubicPolyP3 a b D y =
      y ^ 2 * (y - 1) + a / D * y ^ 2 + b / D * (y - 2) ^ 2 := by
    rw [cubicPolyP3_def]
    field_simp
    ring
  rw [hdecomp]
  have hy_pos : 0 < y := by linarith
  have h1 : 0 ≤ y ^ 2 * (y - 1) := mul_nonneg (sq_nonneg y) (by linarith)
  have h2 : 0 < a / D * y ^ 2 := by positivity
  have h3 : 0 ≤ b / D * (y - 2) ^ 2 := mul_nonneg (div_pos hb hD).le (sq_nonneg _)
  linarith

/-- For `a, b, D > 0`, `P_3` is strictly positive on `[3/2, ∞)` (in particular when
`(15/4) D + 3 a > b` `(3.24)` / `(A2.10)`), so `[3/2, y_2)` is unchanged `(A2.11)`. -/
theorem cubicPolyP3_pos_on_Ici_three_halves_of_bound
    {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (_hbound : b < (15 / 4 : ℝ) * D + 3 * a) {y : ℝ} (hy : (3 / 2 : ℝ) ≤ y) :
    0 < cubicPolyP3 a b D y :=
  cubicPolyP3_pos_of_one_le ha hb hD (by linarith)

/-- For `a, b, D > 0`, `P_3(y)` has no real roots in `[1, ∞)` (and in particular no real roots
in `[3/2, y_2)`). -/
theorem cubicPolyP3_no_roots_ge_one
    {a b D y : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hy : 1 ≤ y) :
    cubicPolyP3 a b D y ≠ 0 :=
  (cubicPolyP3_pos_of_one_le ha hb hD hy).ne'

private lemma endpoint_pos_iff_beta_bounds
    {b gamma beta : ℝ} (hdisc : 0 < waveDiscrim b gamma beta) :
    (0 < gamma * waveRootOne b gamma beta + beta ∧
      0 < gamma * waveRootTwo b gamma beta + beta) ↔
    (0 < beta ∧ gamma ^ 2 * b < beta ^ 2) := by
  have hden : 0 < gamma ^ 2 + 1 := by positivity
  have hsqrt_sq : Real.sqrt (waveDiscrim b gamma beta) ^ 2 = b * (gamma ^ 2 + 1) - beta ^ 2 := by
    rw [Real.sq_sqrt hdisc.le, waveDiscrim_def]
  have hv1_val : gamma * waveRootOne b gamma beta + beta =
      (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1) := by
    rw [waveRootOne_def]
    field_simp
    ring
  have hv2_val : gamma * waveRootTwo b gamma beta + beta =
      (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1) := by
    rw [waveRootTwo_def]
    field_simp
    ring
  have hprod_eq : (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
      (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) =
      (gamma ^ 2 + 1) * (beta ^ 2 - gamma ^ 2 * b) := by
    calc (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
          (beta + gamma * Real.sqrt (waveDiscrim b gamma beta))
        = beta ^ 2 - gamma ^ 2 * Real.sqrt (waveDiscrim b gamma beta) ^ 2 := by ring
      _ = beta ^ 2 - gamma ^ 2 * (b * (gamma ^ 2 + 1) - beta ^ 2) := by rw [hsqrt_sq]
      _ = (gamma ^ 2 + 1) * (beta ^ 2 - gamma ^ 2 * b) := by ring
  rw [hv1_val, hv2_val, div_pos_iff, div_pos_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hb1 : 0 < beta - gamma * Real.sqrt (waveDiscrim b gamma beta) := by
      rcases h1 with ⟨hp, _⟩ | ⟨_, hn⟩ <;> linarith
    have hb2 : 0 < beta + gamma * Real.sqrt (waveDiscrim b gamma beta) := by
      rcases h2 with ⟨hp, _⟩ | ⟨_, hn⟩ <;> linarith
    have hb_pos : 0 < beta := by linarith
    have hprod : 0 < (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
        (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) := mul_pos hb1 hb2
    rw [hprod_eq] at hprod
    exact ⟨hb_pos, by nlinarith⟩
  · rintro ⟨hb_pos, hb2_gt⟩
    have hprod_pos : 0 < (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
        (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) := by nlinarith
    have hsum_pos : 0 < (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) +
        (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) := by linarith
    have hb1 : 0 < beta - gamma * Real.sqrt (waveDiscrim b gamma beta) := by nlinarith
    have hb2 : 0 < beta + gamma * Real.sqrt (waveDiscrim b gamma beta) := by nlinarith
    exact ⟨Or.inl ⟨hb1, hden⟩, Or.inl ⟨hb2, hden⟩⟩

/-- Uniform positivity of the asymptotic limits `\gamma v_{1,2} + \beta > 0` `(3.21)`–`(3.22)` is
equivalent to `\beta > 0` and `\beta^2 > \gamma^2 b` for both signs of `\gamma`, while strict
positivity `u(z) = \gamma v(z) + \beta > 0` for all `z \in ℝ` (`\kappa \ne 0`) holds if and only
if `\beta > 0` and `\beta^2 \ge \gamma^2 b`. -/
theorem concentration_positivity_iff
    {b gamma beta kappa : ℝ} (hkappa : kappa ≠ 0) (hdisc : 0 < waveDiscrim b gamma beta) :
    ((0 < gamma * waveRootOne b gamma beta + beta ∧
        0 < gamma * waveRootTwo b gamma beta + beta) ↔
      (0 < beta ∧ gamma ^ 2 * b < beta ^ 2)) ∧
    ((∀ z : ℝ, 0 < linearAnsatzU gamma beta
        (tanhWaveProfile kappa (waveRootOne b gamma beta) (waveRootTwo b gamma beta)) z) ↔
      (0 < beta ∧ gamma ^ 2 * b ≤ beta ^ 2)) := by
  refine ⟨endpoint_pos_iff_beta_bounds hdisc, ?_⟩
  have hvlt : waveRootOne b gamma beta < waveRootTwo b gamma beta :=
    (waveRoot_vieta hdisc.le).2.2.2 hdisc
  have hlim := tanhWaveProfile_asymptotics hvlt (kappa := kappa)
  have hrange := hlim.1
  have hden : 0 < gamma ^ 2 + 1 := by positivity
  have hsqrt_sq : Real.sqrt (waveDiscrim b gamma beta) ^ 2 = b * (gamma ^ 2 + 1) - beta ^ 2 := by
    rw [Real.sq_sqrt hdisc.le, waveDiscrim_def]
  have hv1_val : gamma * waveRootOne b gamma beta + beta =
      (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1) := by
    rw [waveRootOne_def]
    field_simp
    ring
  have hv2_val : gamma * waveRootTwo b gamma beta + beta =
      (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1) := by
    rw [waveRootTwo_def]
    field_simp
    ring
  have hprod_eq : (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
      (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) =
      (gamma ^ 2 + 1) * (beta ^ 2 - gamma ^ 2 * b) := by
    calc (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
          (beta + gamma * Real.sqrt (waveDiscrim b gamma beta))
        = beta ^ 2 - gamma ^ 2 * Real.sqrt (waveDiscrim b gamma beta) ^ 2 := by ring
      _ = beta ^ 2 - gamma ^ 2 * (b * (gamma ^ 2 + 1) - beta ^ 2) := by rw [hsqrt_sq]
      _ = (gamma ^ 2 + 1) * (beta ^ 2 - gamma ^ 2 * b) := by ring
  constructor
  · intro hu
    have hu0 := hu 0
    rw [linearAnsatzU_def, tanhWaveProfile_def] at hu0
    simp only [mul_zero, Real.tanh_zero, sub_zero] at hu0
    have hmid_val : gamma * ((waveRootTwo b gamma beta + waveRootOne b gamma beta) / 2) + beta =
        beta / (gamma ^ 2 + 1) := by
      rw [waveRootOne_def, waveRootTwo_def]
      field_simp
      ring
    rw [hmid_val, div_pos_iff] at hu0
    have hb_pos : 0 < beta := by
      rcases hu0 with ⟨hp, _⟩ | ⟨_, hn⟩ <;> linarith
    refine ⟨hb_pos, ?_⟩
    by_contra hlt
    push Not at hlt
    have hprod_neg : (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
        (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) < 0 := by nlinarith
    have hsqrt_nn : 0 ≤ Real.sqrt (waveDiscrim b gamma beta) := Real.sqrt_nonneg _
    rcases lt_trichotomy gamma 0 with hg_neg | rfl | hg_pos
    · have hb1_pos : 0 < beta - gamma * Real.sqrt (waveDiscrim b gamma beta) := by nlinarith
      have hb2_neg : beta + gamma * Real.sqrt (waveDiscrim b gamma beta) < 0 := by nlinarith
      have hv2_neg : gamma * waveRootTwo b gamma beta + beta < 0 := by
        rw [hv2_val]
        exact div_neg_of_neg_of_pos hb2_neg hden
      have hmid : -beta / gamma < waveRootTwo b gamma beta := by
        rw [div_lt_iff_of_neg hg_neg, mul_comm]
        linarith
      have hex_pos : ∃ z : ℝ, -beta / gamma ≤ tanhWaveProfile kappa
          (waveRootOne b gamma beta) (waveRootTwo b gamma beta) z := by
        rcases lt_trichotomy kappa 0 with hk_neg | rfl | hk_pos
        · have htop := (hlim.2.2 hk_neg).1
          obtain ⟨z, hz⟩ := ((tendsto_order.mp htop).1 (-beta / gamma) hmid).exists
          exact ⟨z, hz.le⟩
        · exact False.elim (hkappa rfl)
        · have hbot := (hlim.2.1 hk_pos).2.1
          obtain ⟨z, hz⟩ := ((tendsto_order.mp hbot).1 (-beta / gamma) hmid).exists
          exact ⟨z, hz.le⟩
      rcases hex_pos with ⟨z, hz⟩
      have huz := hu z
      rw [linearAnsatzU_def] at huz
      rw [div_le_iff_of_neg hg_neg, mul_comm] at hz
      linarith
    · simp at hprod_neg
      nlinarith
    · have hb2_pos : 0 < beta + gamma * Real.sqrt (waveDiscrim b gamma beta) := by nlinarith
      have hb1_neg : beta - gamma * Real.sqrt (waveDiscrim b gamma beta) < 0 := by nlinarith
      have hv1_neg : gamma * waveRootOne b gamma beta + beta < 0 := by
        rw [hv1_val]
        exact div_neg_of_neg_of_pos hb1_neg hden
      have hmid : waveRootOne b gamma beta < -beta / gamma := by
        rw [lt_div_iff₀ hg_pos, mul_comm]
        linarith
      have hex_neg : ∃ z : ℝ, tanhWaveProfile kappa
          (waveRootOne b gamma beta) (waveRootTwo b gamma beta) z ≤ -beta / gamma := by
        rcases lt_trichotomy kappa 0 with hk_neg | rfl | hk_pos
        · have hbot := (hlim.2.2 hk_neg).2.1
          obtain ⟨z, hz⟩ := ((tendsto_order.mp hbot).2 (-beta / gamma) hmid).exists
          exact ⟨z, hz.le⟩
        · exact False.elim (hkappa rfl)
        · have htop := (hlim.2.1 hk_pos).1
          obtain ⟨z, hz⟩ := ((tendsto_order.mp htop).2 (-beta / gamma) hmid).exists
          exact ⟨z, hz.le⟩
      rcases hex_neg with ⟨z, hz⟩
      have huz := hu z
      rw [linearAnsatzU_def] at huz
      rw [le_div_iff₀ hg_pos, mul_comm] at hz
      linarith
  · rintro ⟨hb_pos, hb2_ge⟩ z
    have hprod_nonneg : 0 ≤ (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) *
        (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) := by nlinarith
    have hsum_pos : 0 < (beta - gamma * Real.sqrt (waveDiscrim b gamma beta)) +
        (beta + gamma * Real.sqrt (waveDiscrim b gamma beta)) := by linarith
    have hb1_nonneg : 0 ≤ beta - gamma * Real.sqrt (waveDiscrim b gamma beta) := by nlinarith
    have hb2_nonneg : 0 ≤ beta + gamma * Real.sqrt (waveDiscrim b gamma beta) := by nlinarith
    have hv1_nonneg : 0 ≤ gamma * waveRootOne b gamma beta + beta := by
      rw [hv1_val]
      exact div_nonneg hb1_nonneg hden.le
    have hv2_nonneg : 0 ≤ gamma * waveRootTwo b gamma beta + beta := by
      rw [hv2_val]
      exact div_nonneg hb2_nonneg hden.le
    rcases hrange z with ⟨hz1, hz2⟩
    rw [linearAnsatzU_def]
    rcases lt_trichotomy gamma 0 with hg_neg | rfl | hg_pos
    · nlinarith
    · linarith
    · nlinarith

/-- Compiling counterexample showing that for `\gamma < 0` and `\beta < 0`, the one-sided
condition `\gamma v_1 + \beta > 0` `(3.21)` holds whenever `\beta^2 < \gamma^2 b` even though
`u(z) = \gamma v(z) + \beta` is strictly negative (for example at `z = 0`). -/
theorem gamma_neg_one_sided_positivity_counterexample :
    ∃ (b gamma beta kappa : ℝ),
      0 < b ∧ beta < 0 ∧ gamma < 0 ∧ kappa ≠ 0 ∧
      0 < waveDiscrim b gamma beta ∧
      0 < gamma * waveRootOne b gamma beta + beta ∧
      linearAnsatzU gamma beta
        (tanhWaveProfile kappa (waveRootOne b gamma beta) (waveRootTwo b gamma beta)) 0 < 0 := by
  refine ⟨2, -1, -1, 1, by norm_num, by norm_num, by norm_num, one_ne_zero, ?_, ?_, ?_⟩
  · rw [waveDiscrim_def]
    norm_num
  · rw [waveRootOne_def, waveDiscrim_def]
    norm_num
    have hsq : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [linearAnsatzU_def, tanhWaveProfile_def, waveRootOne_def, waveRootTwo_def, waveDiscrim_def]
    simp only [mul_zero, Real.tanh_zero, sub_zero]
    ring_nf
    norm_num

/-- Table 1 sign classification (Section 3, Table 1) for positive traveling-wave solutions. -/
theorem table1_sign_classification
    {alpha eps a b D eta gamma beta kappa : ℝ}
    (heps : 0 < eps) (hD : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (hkappa : kappa ≠ 0) (hgamma : gamma ≠ 0) (hbeta : beta ≠ 0)
    (hcon : SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa)
    (hdisc : 0 < waveDiscrim b gamma beta)
    (hpos_u : ∀ z : ℝ, 0 < linearAnsatzU gamma beta
      (tanhWaveProfile kappa (waveRootOne b gamma beta) (waveRootTwo b gamma beta)) z) :
    0 < beta ∧
    (0 < alpha ↔ 0 < gamma * kappa) ∧
    (alpha < 0 ↔ gamma * kappa < 0) ∧
    (0 < alpha ↔ waveSpeed alpha gamma beta < 0) ∧
    (alpha < 0 ↔ 0 < waveSpeed alpha gamma beta) ∧
    (0 < gamma → (0 < alpha ↔ 0 < kappa) ∧ (alpha < 0 ↔ kappa < 0)) ∧
    (gamma < 0 → (0 < alpha ↔ kappa < 0) ∧ (alpha < 0 ↔ 0 < kappa)) := by
  rcases (satisfiesAlgebraicConstraints_iff heps hD ha hb hkappa hgamma hbeta).mp hcon with
    ⟨_, hy_eq, _, halpha, _, _⟩
  have hb_pos : 0 < beta := ((concentration_positivity_iff hkappa hdisc).2.mp hpos_u).1
  have hden_pos : 0 < gamma ^ 2 + 1 := by positivity
  refine ⟨hb_pos, ?_, ?_, ?_, ?_, fun hg_pos ↦ ?_, fun hg_neg ↦ ?_⟩
  · rw [halpha]
    exact ⟨fun h ↦ pos_of_mul_pos_left h hD.le, fun h ↦ mul_pos h hD⟩
  · rw [halpha]
    exact ⟨fun h ↦ neg_of_mul_neg_left h hD.le, fun h ↦ mul_neg_of_neg_of_pos h hD⟩
  · rw [waveSpeed_def, div_neg_iff]
    constructor
    · intro ha_pos
      have hab : 0 < alpha * beta := mul_pos ha_pos hb_pos
      exact Or.inr ⟨by linarith, hden_pos⟩
    · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
      · linarith
      · by_contra hle
        push Not at hle
        have hab : alpha * beta ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hb_pos.le
        linarith
  · rw [waveSpeed_def, div_pos_iff]
    constructor
    · intro ha_neg
      have hab : alpha * beta < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
      exact Or.inl ⟨by linarith, hden_pos⟩
    · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
      · by_contra hge
        push Not at hge
        have hab : 0 ≤ alpha * beta := mul_nonneg hge hb_pos.le
        linarith
      · linarith
  · rw [halpha]
    exact ⟨⟨fun h ↦ pos_of_mul_pos_right (pos_of_mul_pos_left h hD.le) hg_pos.le,
        fun h ↦ mul_pos (mul_pos hg_pos h) hD⟩,
      ⟨fun h ↦ neg_of_mul_neg_right (neg_of_mul_neg_left h hD.le) hg_pos.le,
        fun h ↦ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg_pos h) hD⟩⟩
  · rw [halpha]
    exact ⟨⟨fun h ↦ neg_of_mul_pos_right (pos_of_mul_pos_left h hD.le) hg_neg.le,
        fun h ↦ mul_pos (mul_pos_of_neg_of_neg hg_neg h) hD⟩,
      ⟨fun h ↦ pos_of_mul_neg_right (neg_of_mul_neg_left h hD.le) hg_neg.le,
        fun h ↦ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hg_neg h) hD⟩⟩

/-- Table 2 kink / anti-kink classification (Section 4, Table 2) for `v(z)` and `u(z)`. -/
theorem table2_kink_classification
    {alpha b D gamma beta kappa : ℝ}
    (hD : 0 < D) (halpha : alpha = gamma * kappa * D)
    (hdisc : 0 < waveDiscrim b gamma beta) :
    let v1 := waveRootOne b gamma beta
    let v2 := waveRootTwo b gamma beta
    let V := tanhWaveProfile kappa v1 v2
    let U := linearAnsatzU gamma beta V
    (0 < alpha → 0 < kappa → StrictAnti V ∧ StrictAnti U) ∧
    (0 < alpha → kappa < 0 → StrictMono V ∧ StrictAnti U) ∧
    (alpha < 0 → 0 < kappa → StrictAnti V ∧ StrictMono U) ∧
    (alpha < 0 → kappa < 0 → StrictMono V ∧ StrictMono U) := by
  dsimp only
  have hvlt : waveRootOne b gamma beta < waveRootTwo b gamma beta :=
    (waveRoot_vieta hdisc.le).2.2.2 hdisc
  have hasymp := tanhWaveProfile_asymptotics hvlt (kappa := kappa)
  refine ⟨fun ha hk ↦ ?_, fun ha hk ↦ ?_, fun ha hk ↦ ?_, fun ha hk ↦ ?_⟩
  · rw [halpha] at ha
    have hg : 0 < gamma := pos_of_mul_pos_left (pos_of_mul_pos_left ha hD.le) hk.le
    have hv_anti := (hasymp.2.1 hk).2.2
    refine ⟨hv_anti, fun z1 z2 hz ↦ ?_⟩
    rw [linearAnsatzU_def, linearAnsatzU_def]
    nlinarith [hv_anti hz]
  · rw [halpha] at ha
    have hg : gamma < 0 := neg_of_mul_pos_left (pos_of_mul_pos_left ha hD.le) hk.le
    have hv_mono := (hasymp.2.2 hk).2.2
    refine ⟨hv_mono, fun z1 z2 hz ↦ ?_⟩
    rw [linearAnsatzU_def, linearAnsatzU_def]
    nlinarith [hv_mono hz]
  · rw [halpha] at ha
    have hg : gamma < 0 := neg_of_mul_neg_left (neg_of_mul_neg_left ha hD.le) hk.le
    have hv_anti := (hasymp.2.1 hk).2.2
    refine ⟨hv_anti, fun z1 z2 hz ↦ ?_⟩
    rw [linearAnsatzU_def, linearAnsatzU_def]
    nlinarith [hv_anti hz]
  · rw [halpha] at ha
    have hg : 0 < gamma := pos_of_mul_neg_left (neg_of_mul_neg_left ha hD.le) hk.le
    have hv_mono := (hasymp.2.2 hk).2.2
    refine ⟨hv_mono, fun z1 z2 hz ↦ ?_⟩
    rw [linearAnsatzU_def, linearAnsatzU_def]
    nlinarith [hv_mono hz]

/-- Dimensional coupling expression `y = D / \varepsilon = \bar{\xi} g / (\bar{\varepsilon} r)`
in Equation `(4.1)`. -/
theorem dimensional_coupling_y_eq
    {K xiBar M epsBar r g : ℝ}
    (hK : K ≠ 0) (hM : M ≠ 0) (heps : epsBar ≠ 0) (hr : r ≠ 0) (hg : g ≠ 0) :
    paramY (dimD K xiBar M) (dimEps epsBar r K g M) = xiBar * g / (epsBar * r) := by
  rw [paramY_def, dimD_def, dimEps_def]
  field_simp

/-- Dimensional ordering threshold `a + K \bar{\xi} / (2 M) < s g / r` in Equation `(4.3)`. -/
theorem dimensional_ordering_threshold_iff
    {a K xiBar M s g r : ℝ} :
    a + (1 / 2 : ℝ) * dimD K xiBar M < dimB s g r ↔
      a + K * xiBar / (2 * M) < s * g / r := by
  rw [dimD_def, dimB_def]
  have h1 : (1 / 2 : ℝ) * (K * xiBar / M) = K * xiBar / (2 * M) := by ring
  rw [h1]

/-- Smaller viscosity extremum `\bar{y}_1 = \frac{3}{2} - \frac{\sqrt{3}}{2}` in `(A3.1)`. -/
@[expose] noncomputable def viscosityExtremaOne : ℝ := 3 / 2 - Real.sqrt 3 / 2

lemma viscosityExtremaOne_def : viscosityExtremaOne = 3 / 2 - Real.sqrt 3 / 2 := rfl

/-- Larger viscosity extremum `\bar{y}_2 = \frac{3}{2} + \frac{\sqrt{3}}{2}` in `(A3.1)`. -/
@[expose] noncomputable def viscosityExtremaTwo : ℝ := 3 / 2 + Real.sqrt 3 / 2

lemma viscosityExtremaTwo_def : viscosityExtremaTwo = 3 / 2 + Real.sqrt 3 / 2 := rfl

/-- Appendix 3 viscosity extremum and threshold `(4.4)` / `(A3.2)`:
`\bar{y}_2 = \frac{3}{2} + \frac{\sqrt{3}}{2} \in (3/2, 4)` is the unique critical point of
`\eta(y)` on `[3/2, 4)` (achieving the maximum `4 - 2\sqrt{3}`), `\bar{y}_2 < y_2` holds iff
`(2 + \sqrt{3})[(1 + \sqrt{3})D + 2a] < 2b`, and otherwise `\eta(y)` is strictly increasing on
`[3/2, y_2)`. -/
theorem appendix3_viscosity_maximum
    {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) :
    (3 / 2 : ℝ) < viscosityExtremaTwo ∧
    viscosityExtremaTwo < 4 ∧
    deriv viscosityOfY viscosityExtremaTwo = 0 ∧
    viscosityOfY viscosityExtremaTwo = 4 - 2 * Real.sqrt 3 ∧
    (∀ y1 y2 : ℝ, (3 / 2 : ℝ) ≤ y1 → y1 < y2 → y2 ≤ viscosityExtremaTwo →
      viscosityOfY y1 < viscosityOfY y2) ∧
    (∀ y1 y2 : ℝ, viscosityExtremaTwo ≤ y1 → y1 < y2 → y2 < 4 →
      viscosityOfY y2 < viscosityOfY y1) ∧
    (viscosityExtremaTwo < yRootTwo a b D ↔
      (2 + Real.sqrt 3) * ((1 + Real.sqrt 3) * D + 2 * a) < 2 * b) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy2_gt : (3 / 2 : ℝ) < viscosityExtremaTwo := by
    rw [viscosityExtremaTwo_def]
    linarith
  have hy2_lt4 : viscosityExtremaTwo < 4 := by
    rw [viscosityExtremaTwo_def]
    linarith
  have hdiff_id : ∀ u v : ℝ, u ≠ 0 → u ≠ 1 → v ≠ 0 → v ≠ 1 →
      viscosityOfY v - viscosityOfY u =
        (v - u) * (-2 * u * v + 3 * (u + v) - 3) / ((u - 1) * u * (v - 1) * v) := by
    intro u v hu0 hu1 hv0 hv1
    rw [viscosityOfY_def, viscosityOfY_def]
    have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hv1' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
    field_simp
    ring
  have hd_formula : ∀ y : ℝ, y ≠ 0 → y ≠ 1 →
      HasDerivAt viscosityOfY ((-2 * y ^ 2 + 6 * y - 3) / ((y - 1) * y) ^ 2) y := by
    intro y hy0 hy1
    have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
    have hden_ne : (y - 1) * y ≠ 0 := mul_ne_zero hy1' hy0
    have hnum : HasDerivAt (fun ζ : ℝ ↦ 2 * ζ - 3) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul 2).sub_const 3
    have hden : HasDerivAt (fun ζ : ℝ ↦ (ζ - 1) * ζ) (2 * y - 1) y := by
      convert ((hasDerivAt_id y).sub_const 1).mul (hasDerivAt_id y) using 1
      · ext ζ
        simp
      · simp
        ring
    have hq := hnum.div hden hden_ne
    have hfn : ((fun ζ : ℝ ↦ 2 * ζ - 3) / fun ζ : ℝ ↦ (ζ - 1) * ζ) = viscosityOfY := by
      ext ζ
      rfl
    rw [hfn] at hq
    convert hq using 1
    field_simp
    ring
  have hd_zero : deriv viscosityOfY viscosityExtremaTwo = 0 := by
    have hy0 : viscosityExtremaTwo ≠ 0 := by linarith
    have hy1 : viscosityExtremaTwo ≠ 1 := by linarith
    rw [(hd_formula viscosityExtremaTwo hy0 hy1).deriv]
    have hnum0 : -2 * viscosityExtremaTwo ^ 2 + 6 * viscosityExtremaTwo - 3 = 0 := by
      rw [viscosityExtremaTwo_def]
      calc -2 * (3 / 2 + Real.sqrt 3 / 2) ^ 2 + 6 * (3 / 2 + Real.sqrt 3 / 2) - 3
          = (3 - Real.sqrt 3 ^ 2) / 2 := by ring
        _ = 0 := by rw [hsqrt3_sq]; ring
    rw [hnum0, zero_div]
  have hval : viscosityOfY viscosityExtremaTwo = 4 - 2 * Real.sqrt 3 := by
    rw [viscosityOfY_def, viscosityExtremaTwo_def]
    have hnum_eq : 2 * (3 / 2 + Real.sqrt 3 / 2) - 3 = Real.sqrt 3 := by ring
    have hden_eq : (3 / 2 + Real.sqrt 3 / 2 - 1) * (3 / 2 + Real.sqrt 3 / 2) =
        (3 + 2 * Real.sqrt 3) / 2 := by
      calc (3 / 2 + Real.sqrt 3 / 2 - 1) * (3 / 2 + Real.sqrt 3 / 2)
          = (3 + 4 * Real.sqrt 3 + Real.sqrt 3 ^ 2) / 4 := by ring
        _ = (3 + 2 * Real.sqrt 3) / 2 := by rw [hsqrt3_sq]; ring
    rw [hnum_eq, hden_eq]
    have hne : (3 + 2 * Real.sqrt 3) / 2 ≠ 0 := by positivity
    field_simp
    have hsq_id : 2 * Real.sqrt 3 =
        (4 - 2 * Real.sqrt 3) * (3 + 2 * Real.sqrt 3) - (12 - 4 * Real.sqrt 3 ^ 2) := by ring
    rw [hsqrt3_sq] at hsq_id
    linarith
  have hmono_left : ∀ y1 y2 : ℝ, (3 / 2 : ℝ) ≤ y1 → y1 < y2 → y2 ≤ viscosityExtremaTwo →
      viscosityOfY y1 < viscosityOfY y2 := by
    intro y1 y2 hy1_lo hlt hy2_hi
    apply sub_pos.mp
    rw [hdiff_id y1 y2 (by linarith) (by linarith) (by linarith) (by linarith)]
    have hden_pos : 0 < (y1 - 1) * y1 * (y2 - 1) * y2 := by
      have hy1_sub : 0 < y1 - 1 := by linarith
      have hy1_pos : 0 < y1 := by linarith
      have hy2_sub : 0 < y2 - 1 := by linarith
      have hy2_pos : 0 < y2 := by linarith
      positivity
    have h0 : -2 * viscosityExtremaTwo ^ 2 + 6 * viscosityExtremaTwo - 3 = 0 := by
      rw [viscosityExtremaTwo_def]
      calc -2 * (3 / 2 + Real.sqrt 3 / 2) ^ 2 + 6 * (3 / 2 + Real.sqrt 3 / 2) - 3
          = (3 - Real.sqrt 3 ^ 2) / 2 := by ring
        _ = 0 := by rw [hsqrt3_sq]; ring
    have hid3 : -2 * y1 * y2 + 3 * (y1 + y2) - 3 =
        (viscosityExtremaTwo - y1) * (2 * y2 - 3) +
        (viscosityExtremaTwo - y2) * (2 * viscosityExtremaTwo - 3) := by
      linear_combination h0
    have ha1 : 0 < viscosityExtremaTwo - y1 := by linarith
    have ha2 : 0 < 2 * y2 - 3 := by linarith
    have hb1 : 0 ≤ viscosityExtremaTwo - y2 := by linarith
    have hb2 : 0 < 2 * viscosityExtremaTwo - 3 := by linarith
    have hpoly_pos : 0 < -2 * y1 * y2 + 3 * (y1 + y2) - 3 := by nlinarith
    exact div_pos (mul_pos (sub_pos.mpr hlt) hpoly_pos) hden_pos
  have hanti_right : ∀ y1 y2 : ℝ, viscosityExtremaTwo ≤ y1 → y1 < y2 → y2 < 4 →
      viscosityOfY y2 < viscosityOfY y1 := by
    intro y1 y2 hy1_lo hlt hy2_hi
    apply sub_neg.mp
    rw [hdiff_id y1 y2 (by linarith) (by linarith) (by linarith) (by linarith)]
    have hden_pos : 0 < (y1 - 1) * y1 * (y2 - 1) * y2 := by
      have hy1_sub : 0 < y1 - 1 := by linarith
      have hy1_pos : 0 < y1 := by linarith
      have hy2_sub : 0 < y2 - 1 := by linarith
      have hy2_pos : 0 < y2 := by linarith
      positivity
    have h0 : -2 * viscosityExtremaTwo ^ 2 + 6 * viscosityExtremaTwo - 3 = 0 := by
      rw [viscosityExtremaTwo_def]
      calc -2 * (3 / 2 + Real.sqrt 3 / 2) ^ 2 + 6 * (3 / 2 + Real.sqrt 3 / 2) - 3
          = (3 - Real.sqrt 3 ^ 2) / 2 := by ring
        _ = 0 := by rw [hsqrt3_sq]; ring
    have hid3 : -2 * y1 * y2 + 3 * (y1 + y2) - 3 =
        -((y1 - viscosityExtremaTwo) * (2 * y2 - 3) +
          (y2 - viscosityExtremaTwo) * (2 * viscosityExtremaTwo - 3)) := by
      linear_combination h0
    have ha1 : 0 ≤ y1 - viscosityExtremaTwo := by linarith
    have ha2 : 0 < 2 * y2 - 3 := by linarith
    have hb1 : 0 < y2 - viscosityExtremaTwo := by linarith
    have hb2 : 0 < 2 * viscosityExtremaTwo - 3 := by linarith
    have hpoly_neg : -2 * y1 * y2 + 3 * (y1 + y2) - 3 < 0 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hpoly_neg) hden_pos
  have hthresh : viscosityExtremaTwo < yRootTwo a b D ↔
      (2 + Real.sqrt 3) * ((1 + Real.sqrt 3) * D + 2 * a) < 2 * b := by
    have h1 := appendix1_interval_bounds ha hb hD
    have hy1_lt : yRootOne a b D < viscosityExtremaTwo := lt_trans h1.2.1 hy2_gt
    have hp2_iff : viscosityExtremaTwo < yRootTwo a b D ↔
        quadPolyP2 a b D viscosityExtremaTwo < 0 := by
      rw [(quadPolyP2_factor_and_roots hD hb viscosityExtremaTwo).2.2]
      exact ⟨fun h ↦ ⟨hy1_lt, h⟩, fun h ↦ h.2⟩
    rw [hp2_iff]
    have hD' : D ≠ 0 := hD.ne'
    have hident : 2 * (3 + Real.sqrt 3) * D * quadPolyP2 a b D viscosityExtremaTwo =
        3 * ((2 + Real.sqrt 3) * ((1 + Real.sqrt 3) * D + 2 * a) - 2 * b) := by
      rw [quadPolyP2_def, viscosityExtremaTwo_def]
      have hclear : 2 * (3 + Real.sqrt 3) * D *
          ((3 / 2 + Real.sqrt 3 / 2) ^ 2 +
            (a + b - D) / D * (3 / 2 + Real.sqrt 3 / 2) - 3 * b / D) =
          (3 + Real.sqrt 3) *
            ((3 + Real.sqrt 3) ^ 2 * D + 2 * (a + b - D) * (3 + Real.sqrt 3) - 12 * b) / 2 := by
        field_simp
        ring
      rw [hclear, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      have hpoly_id : (3 + Real.sqrt 3) *
            ((3 + Real.sqrt 3) ^ 2 * D + 2 * (a + b - D) * (3 + Real.sqrt 3) - 12 * b) -
          3 * ((2 + Real.sqrt 3) * ((1 + Real.sqrt 3) * D + 2 * a) - 2 * b) * 2 =
          (2 * a + 2 * b + (Real.sqrt 3 + 1) * D) * (Real.sqrt 3 ^ 2 - 3) := by ring
      rw [hsqrt3_sq] at hpoly_id
      linarith
    have hpos_scale : 0 < 2 * (3 + Real.sqrt 3) * D := by positivity
    constructor <;> intro h <;> nlinarith
  exact ⟨hy2_gt, hy2_lt4, hd_zero, hval, hmono_left, hanti_right, hthresh⟩

/-- Monotonicity of `\sigma^2` with respect to `D > 0` for fixed `y \in [3/2, 4)` (Section 4). -/
theorem sigmaSqOfY_strictMono_in_D
    {a b y D₁ D₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy_lo : (3 / 2 : ℝ) ≤ y) (hy_hi : y < 4)
    (hD₁ : 0 < D₁) (hD_lt : D₁ < D₂) :
    sigmaSqOfY a b D₁ y < sigmaSqOfY a b D₂ y := by
  rw [sigmaSqOfY_def, sigmaSqOfY_def]
  have hy_sub : 0 < y - 1 := by linarith
  have h4y_pos : 0 < 4 - y := by linarith
  have hfrac_pos : 0 < (y - 1) / (4 - y) := div_pos hy_sub h4y_pos
  have hD₂ : 0 < D₂ := lt_trans hD₁ hD_lt
  have h1 : D₁ * y ^ 2 + y * (a - D₁) + b = D₁ * y * (y - 1) + a * y + b := by ring
  have h2 : D₂ * y ^ 2 + y * (a - D₂) + b = D₂ * y * (y - 1) + a * y + b := by ring
  rw [h1, h2]
  have hinner_lt : D₁ * y * (y - 1) + a * y + b < D₂ * y * (y - 1) + a * y + b := by
    have : 0 < y * (y - 1) := by positivity
    nlinarith
  have hinner_pos : 0 < D₁ * y * (y - 1) + a * y + b := by
    have : 0 < D₁ * y * (y - 1) := by positivity
    have : 0 < a * y := by positivity
    linarith
  have hstep1 : 2 * D₁ * ((y - 1) / (4 - y)) * (D₁ * y * (y - 1) + a * y + b) <
      2 * D₁ * ((y - 1) / (4 - y)) * (D₂ * y * (y - 1) + a * y + b) :=
    mul_lt_mul_of_pos_left hinner_lt (by positivity)
  have hstep2 : 2 * D₁ * ((y - 1) / (4 - y)) * (D₂ * y * (y - 1) + a * y + b) <
      2 * D₂ * ((y - 1) / (4 - y)) * (D₂ * y * (y - 1) + a * y + b) :=
    mul_lt_mul_of_pos_right (by nlinarith) (lt_trans hinner_pos hinner_lt)
  exact lt_trans hstep1 hstep2

/-- End-to-end existence theorem for positive hyperbolic-tangent traveling-wave solutions
in the full allowed parameter regime `3/2 \le y < y_2` (valid unconditionally for `a, b, D > 0`),
realizing each sign branch `(sGamma, sKappa) ∈ {±1}²` for `(\gamma, \kappa)`. -/
theorem exists_positive_travelingWave_solution
    {eps a b D : ℝ} (heps : 0 < eps) (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hy_lo : (3 / 2 : ℝ) ≤ paramY D eps) (hy_hi : paramY D eps < yRootTwo a b D)
    (sGamma sKappa : ℝ) (hsGamma : sGamma ^ 2 = 1) (hsKappa : sKappa ^ 2 = 1) :
    ∃ alpha eta gamma beta kappa : ℝ,
      0 < sGamma * gamma ∧
      0 < sKappa * kappa ∧
      0 < waveDiscrim b gamma beta ∧
      SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa ∧
      (let v1 := waveRootOne b gamma beta
       let v2 := waveRootTwo b gamma beta
       let V := tanhWaveProfile kappa v1 v2
       let U := linearAnsatzU gamma beta V
       let sigma := waveSpeed alpha gamma beta
       IsDimensionlessModifiedEOMSolution alpha eps a b D eta
         (fun x t ↦ U (x - sigma * t)) (fun x t ↦ V (x - sigma * t)) ∧
       ∀ x t : ℝ, 0 < U (x - sigma * t)) := by
  set y := paramY D eps
  have hy2_lt4 : yRootTwo a b D < 4 := (appendix1_interval_bounds ha hb hD).1
  have hy_lt4 : y < 4 := lt_trans hy_hi hy2_lt4
  have hy_gt1 : 1 < y := by linarith
  have h4y_pos : 0 < 4 - y := by linarith
  have hy_pos : 0 < y := by linarith
  set gamma := sGamma * Real.sqrt (y - 1)
  set kappa := sKappa * Real.sqrt (1 / (2 * eps))
  set beta := Real.sqrt (betaSqOfY a b D y)
  set alpha := gamma * kappa * D
  set eta := viscosityOfY y
  have hsGamma_gamma : 0 < sGamma * gamma := by
    have h : sGamma * gamma = sGamma ^ 2 * Real.sqrt (y - 1) := by
      rw [show gamma = sGamma * Real.sqrt (y - 1) from rfl]
      ring
    rw [h, hsGamma, one_mul]
    exact Real.sqrt_pos.mpr (by linarith)
  have hsKappa_kappa : 0 < sKappa * kappa := by
    have h : sKappa * kappa = sKappa ^ 2 * Real.sqrt (1 / (2 * eps)) := by
      rw [show kappa = sKappa * Real.sqrt (1 / (2 * eps)) from rfl]
      ring
    rw [h, hsKappa, one_mul]
    exact Real.sqrt_pos.mpr (by positivity)
  have hg2 : gamma ^ 2 = y - 1 := by
    rw [show gamma = sGamma * Real.sqrt (y - 1) from rfl, mul_pow, hsGamma, one_mul,
      Real.sq_sqrt (by linarith)]
  have hk2 : kappa ^ 2 = 1 / (2 * eps) := by
    rw [show kappa = sKappa * Real.sqrt (1 / (2 * eps)) from rfl, mul_pow, hsKappa, one_mul,
      Real.sq_sqrt (by positivity)]
  have hbetaSq_pos : 0 < betaSqOfY a b D y := by
    rw [betaSqOfY_def]
    have h1 : b + y * (a - D + y * D) = D * y * (y - 1) + a * y + b := by ring
    rw [h1]
    have ht1 : 0 < D * y * (y - 1) := by positivity
    have ht2 : 0 < a * y := by positivity
    have hnum_pos : 0 < D * y * (y - 1) + a * y + b := by linarith
    positivity
  have hbeta_pos : 0 < beta := Real.sqrt_pos.mpr hbetaSq_pos
  have hb2 : beta ^ 2 = betaSqOfY a b D y := Real.sq_sqrt hbetaSq_pos.le
  have hgamma_ne : gamma ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hg2
    linarith
  have hkappa_ne : kappa ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hk2
    have : (0 : ℝ) < 1 / (2 * eps) := by positivity
    linarith
  have hcon : SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa :=
    (satisfiesAlgebraicConstraints_iff heps hD ha hb hkappa_ne hgamma_ne hbeta_pos.ne').mpr
      ⟨hk2, by linarith, hy_lt4, rfl, rfl, hb2⟩
  have hp2_neg : quadPolyP2 a b D y < 0 :=
    ((appendix1_interval_bounds ha hb hD).2.2.2 y).mpr ⟨hy_lo, hy_hi⟩ |>.2.2
  have hdisc : 0 < waveDiscrim b gamma beta :=
    (waveDiscrim_iff_quadPolyP2 hD hy_pos hy_lt4 (by linarith) hb2).2.mpr hp2_neg
  have hp3_pos : 0 < cubicPolyP3 a b D y :=
    cubicPolyP3_pos_of_one_le ha hb hD (by linarith)
  have hb2_gt : gamma ^ 2 * b < beta ^ 2 :=
    (betaSq_cmp_gammaSq_mul_b_iff_cubicPolyP3 hD hy_lt4 (by linarith) hb2).1.mpr hp3_pos
  have hpos_z := (concentration_positivity_iff hkappa_ne hdisc).2.mpr ⟨hbeta_pos, hb2_gt.le⟩
  refine ⟨alpha, eta, gamma, beta, kappa, hsGamma_gamma, hsKappa_kappa, hdisc, hcon, ?_⟩
  dsimp only
  refine ⟨tanhWave_solves_dimensionlessPDE hkappa_ne hdisc.le hcon, fun x t ↦ hpos_z (x - _ * t)⟩

/-- Concrete non-vacuity witness showing all hypotheses of `exists_positive_travelingWave_solution`
are jointly satisfied on genuine physical parameters (`a = 1, b = 2, D = 1, \varepsilon = 5/8`),
yielding non-trivial positive traveling-wave solutions for both `\gamma > 0` and `\gamma < 0`. -/
theorem concrete_nonvacuous_regime_witness :
    (3 / 2 : ℝ) ≤ paramY 1 (5 / 8) ∧
    paramY 1 (5 / 8) < yRootTwo 1 2 1 ∧
    (2 : ℝ) < (15 / 4 : ℝ) * 1 + 3 * 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [paramY_def]
    norm_num
  · rw [paramY_def, yRootTwo_def]
    have hsq : (26 : ℝ) < 5 * Real.sqrt 28 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26)]
      have h5 : (5 : ℝ) * Real.sqrt 28 = Real.sqrt (25 * 28) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25)]
        have h25 : Real.sqrt 25 = 5 := by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
        rw [h25]
      rw [h5]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num
    linarith

end

end Papers.arxiv_2511_14690
