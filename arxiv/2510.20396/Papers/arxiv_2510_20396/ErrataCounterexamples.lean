module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Handan Oztekin, "A review on
   the Vn-slant helices in lightlike cone Qn+1 En+2", arXiv:2510.20396,
   https://arxiv.org/abs/2510.20396. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20396.Examples
public import Papers.arxiv_2510_20396.ExamplesHighDim

/-!
# Counterexamples for Source Discrepancies in `arXiv:2510.20396v1`

This module evaluates the concrete $V_2$-slant helix witnesses constructed in
`Papers.arxiv_2510_20396.Examples` and the $V_4$-slant helix witness constructed in
`Papers.arxiv_2510_20396.ExamplesHighDim` to prove explicit counterexamples to the uncorrected
typographical, index, dimension, and implicit-assumption expressions documented in `README.md`
(`## Formalization Notes`).

## Main declarations

* `erratum_eq_3_5_counterexample`: refutes the literal eq. (3.5) expression at $n = 2$, $i = 1$ on
  `exampleCurve` with `timelikeAxis` ($\eta_2'(1) = 0 \ne -5/12$).
* `erratum_eq_3_5_mid_counterexample`: refutes the literal eq. (3.5) expression at $n = 4$,
  $i = 2$ on `exampleCurve4` with `example4Axis`, where both $\tau_1$ and $\tau_2$ are present
  and $\eta_1(1) = -1$ ($\eta_3'(1) = -4/3 \ne -10/3$).
* `erratum_H_index_counterexample`: distinguishes $H_{n-2}$ from $H_{n+2}$ in eq. (3.22) and
  Theorem 1 on `exampleSlantHelixTimelike` ($H_0(1) = 0 \ne -25/13 = H_4(1)$).
* `erratum_thm1_H1_dim_counterexample`: shows $H_1 = \tau_1 / \kappa_2$ fails in higher dimensions
  ($n = 4$) on `exampleSlantHelix4` ($H_1(1) = 1 \ne -1 = \tau_1(1) / \kappa_2(1)$).
* `erratum_thm2_timelike_counterexample`: shows the unit-spacelike sign in Theorem 2 (eq. (3.28))
  fails for the unit timelike axis `exampleSlantHelixTimelike`.
* `erratum_thm3_case3_counterexample`: shows the omitted $1/\tau_1$ factor is required in
  Theorem 3, Case 3 (line 787) on `exampleSlantHelixSpacelike`.
* `erratum_thm3_case5_index_counterexample`: distinguishes $G_{n+1}$ from $G_{n+2}$ in Theorem 3,
  Case 5 (line 790) on `exampleSlantHelixTimelike`.
* `erratum_thm3_nonconst_eta2_counterexample`: shows the $-\mu H_k$ terms are required in
  Theorem 3 (eqs. (3.31), (3.33)) on `exampleSlantHelixNonconstEta2`.
-/

public section

namespace Papers.arxiv_2510_20396

private lemma timelike_eta2_one :
    lorentzInner 2 (exampleCurve.V ⟨0, by omega⟩ 1) exampleSlantHelixTimelike.W =
      -(13 / 20 : ℝ) := by
  rw [exampleSlantHelixTimelike_W, exampleCurve_V_zero one_ne_zero, lorentzInner_four,
    exampleV1_def, timelikeAxis_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma timelike_eta2_one_ne_zero :
    lorentzInner 2 (exampleCurve.V ⟨0, by omega⟩ 1) exampleSlantHelixTimelike.W ≠ 0 := by
  rw [timelike_eta2_one]
  norm_num

private lemma timelike_H3_one :
    exampleSlantHelixTimelike.harmonicCurv 3 1 = 9 / 13 := by
  have hm := exampleSlantHelixTimelike.harmonicCurv_V_last_mul zero_lt_one timelike_eta2_one_ne_zero
  rw [timelike_eta2_one, exampleSlantHelixTimelike_η_last] at hm
  change exampleSlantHelixTimelike.harmonicCurv 3 1 * (-(13 / 20)) = -(9 / 20) at hm
  linarith

private lemma timelike_H4_one :
    exampleSlantHelixTimelike.harmonicCurv 4 1 = -(25 / 13 : ℝ) := by
  rw [exampleSlantHelixTimelike.harmonicCurv_last 1, timelike_eta2_one,
    exampleSlantHelixTimelike_W, exampleCurve_y one_ne_zero, lorentzInner_four, exampleY_def,
    timelikeAxis_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Counterexample to the literal eq. (3.5) expression at $n = 2$, $i = 1$, $s = 1$: on
`exampleCurve` with `timelikeAxis` ($\tau_0 = 0$), $\eta_2'(1) = 0$, whereas $\kappa_1(1)
\eta_4(1) + \tau_1(1)(\eta_3(1) + \eta_1(1)) = -5/12 \ne 0$. -/
theorem erratum_eq_3_5_counterexample :
    deriv (frameCoeff exampleCurve timelikeAxis 2) 1 ≠
      exampleCurve.κ ⟨0, by omega⟩ 1 * frameCoeff exampleCurve timelikeAxis 4 1 +
        exampleCurve.τ ⟨0, by omega⟩ 1 *
          (frameCoeff exampleCurve timelikeAxis 3 1 +
            frameCoeff exampleCurve timelikeAxis 1 1) := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hd := deriv_frameCoeff_two exampleCurve timelikeAxis h1
  have hη₁ : frameCoeff exampleCurve timelikeAxis 1 1 = 5 / 4 := by
    rw [frameCoeff_one, exampleCurve_y one_ne_zero, lorentzInner_four, exampleY_def,
      timelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hη₃ : frameCoeff exampleCurve timelikeAxis 3 1 = -(9 / 20 : ℝ) := by
    have hv := frameCoeff_V exampleCurve timelikeAxis ⟨1, by omega⟩ 1
    rw [show (⟨1, by omega⟩ : Fin 2).1 + 2 = 3 from rfl] at hv
    rw [hv, exampleCurve_V_one one_ne_zero, lorentzInner_four, exampleV2_def, timelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hη₄ : frameCoeff exampleCurve timelikeAxis 4 1 = -(13 / 20 : ℝ) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, frameCoeff_last, exampleCurve_x one_ne_zero,
      lorentzInner_four, exampleX_def, timelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hd, show (2 + 2 : ℕ) = 4 from rfl, hη₁, hη₃, hη₄, exampleCurve_κ_zero, exampleCurve_τ_zero]
  norm_num

/-- Counterexample to the literal eq. (3.5) expression in higher dimension at $n = 4$, $i = 2$,
$s = 1$: on `exampleCurve4` with `example4Axis`, both $\tau_1(1) = 2$ and $\tau_2(1) = 2$ exist
and $\eta_1(1) = -1$, so $\eta_3'(1) = -4/3 \ne -10/3 = \kappa_2 \eta_6 - \tau_1 \eta_2 +
\tau_2(\eta_4 + \eta_1)$. -/
theorem erratum_eq_3_5_mid_counterexample :
    deriv (frameCoeff exampleCurve4 example4Axis 3) 1 ≠
      exampleCurve4.κ ⟨1, by omega⟩ 1 * frameCoeff exampleCurve4 example4Axis 6 1 -
        exampleCurve4.τ ⟨0, by omega⟩ 1 * frameCoeff exampleCurve4 example4Axis 2 1 +
        exampleCurve4.τ ⟨1, by omega⟩ 1 *
          (frameCoeff exampleCurve4 example4Axis 4 1 +
            frameCoeff exampleCurve4 example4Axis 1 1) := by
  rw [exampleCurve4_deriv_frameCoeff_mid_witness, exampleCurve4_τ ⟨1, by omega⟩ 1,
    exampleSlantHelix4_eta1_at_one]
  linarith

/-- Counterexample distinguishing $H_{n-2}$ from $H_{n+2}$ in Definition 2, eqs. (3.17), (3.22),
and Theorem 1: for $n = 2$ at $s = 1$ on `exampleSlantHelixTimelike`, $H_{2-2}(1) = H_0(1) = 0 \ne
-25/13 = H_4(1) = H_{2+2}(1)$. -/
theorem erratum_H_index_counterexample :
    exampleSlantHelixTimelike.harmonicCurv (2 - 2) 1 ≠
      exampleSlantHelixTimelike.harmonicCurv (2 + 2) 1 := by
  have h0 : exampleSlantHelixTimelike.harmonicCurv 0 1 = 0 :=
    exampleSlantHelixTimelike.harmonicCurv_zero 1
  rw [show (2 - 2 : ℕ) = 0 from rfl, show (2 + 2 : ℕ) = 4 from rfl, h0, timelike_H4_one]
  norm_num

/-- Counterexample showing $H_1 = \tau_1 / \kappa_2$ fails for $n \ge 3$: on `exampleSlantHelix4`
($n = 4$) at $s = 1$, $H_1(1) = 1 \ne -1 = \tau_1(1) / \kappa_2(1)$ (whereas eq. (3.11) holds with
$H_4(1) = (\kappa_4(1) / \tau_3(1)) H_1(1) = 1$). -/
theorem erratum_thm1_H1_dim_counterexample :
    exampleSlantHelix4.harmonicCurv 1 1 ≠
      exampleCurve4.τ ⟨0, by omega⟩ 1 / exampleCurve4.κ ⟨1, by omega⟩ 1 := by
  have h1 : exampleSlantHelix4.harmonicCurv 1 1 = 1 := by
    rw [exampleSlantHelix4.harmonicCurv_one 1, exampleSlantHelix4_eta2_eq 1,
      exampleSlantHelix4_W, exampleCurve4_x, lorentzInner_six, example4X_def, example4Axis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [h1, exampleCurve4_τ, exampleCurve4_κ_one]
  norm_num

/-- Counterexample showing the unit-spacelike sign in Theorem 2 (eq. (3.28)) fails for a unit
timelike axis: on `exampleSlantHelixTimelike` at $s = 1$ ($\langle W_{\mathrm{time}},
W_{\mathrm{time}} \rangle = -1$), $H_3^2 / \eta_3^2 - 2 H_1 H_4 = 1050/169 \ne 250/169 =
H_2^2 + H_3^2$. -/
theorem erratum_thm2_timelike_counterexample :
    exampleSlantHelixTimelike.harmonicCurv 3 1 ^ 2 / exampleSlantHelixTimelike.η_last ^ 2 -
      2 * exampleSlantHelixTimelike.harmonicCurv 1 1 *
        exampleSlantHelixTimelike.harmonicCurv 4 1 ≠
      ∑ i : Fin 2, exampleSlantHelixTimelike.harmonicCurv (i.1 + 2) 1 ^ 2 := by
  have hη₂_ne := timelike_eta2_one_ne_zero
  have h1 : exampleSlantHelixTimelike.harmonicCurv 1 1 = 1 := by
    rw [exampleSlantHelixTimelike.harmonicCurv_one_of_n_eq_two rfl zero_lt_one hη₂_ne,
      exampleCurve_τ_zero, exampleCurve_κ_one]
    norm_num
  have h2 : exampleSlantHelixTimelike.harmonicCurv 2 1 = 1 :=
    exampleSlantHelixTimelike.harmonicCurv_two hη₂_ne
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd]
  rw [h1, h2, timelike_H3_one, timelike_H4_one, exampleSlantHelixTimelike_η_last]
  norm_num

/-- Counterexample to the omitted $1/\tau_1$ factor in Theorem 3, Case 3 (line 787): on
`exampleSlantHelixSpacelike` at $s = 1$, $G_3(1) = -3/4$, whereas $G_4(1) - \kappa_1(1) G_1(1) =
1 \ne -3/4$ ($\tau_1(1) = -4/3$). -/
theorem erratum_thm3_case3_counterexample :
    exampleSlantHelixSpacelike.normalizedHarmonicCurv 3 1 ≠
      exampleSlantHelixSpacelike.normalizedHarmonicCurv 4 1 -
        exampleCurve.κ ⟨0, by omega⟩ 1 *
          exampleSlantHelixSpacelike.normalizedHarmonicCurv 1 1 := by
  have hη₂ : lorentzInner 2 (exampleCurve.V ⟨0, by omega⟩ 1)
      exampleSlantHelixSpacelike.W = 4 / 5 := by
    rw [exampleSlantHelixSpacelike_W, exampleCurve_V_zero one_ne_zero, lorentzInner_four,
      exampleV1_def, spacelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hη₂_ne : lorentzInner 2 (exampleCurve.V ⟨0, by omega⟩ 1)
      exampleSlantHelixSpacelike.W ≠ 0 := by
    rw [hη₂]
    norm_num
  rw [exampleSlantHelixSpacelike.normalizedHarmonicCurv_eq_self 3 hη₂_ne,
    exampleSlantHelixSpacelike.normalizedHarmonicCurv_eq_self 4 hη₂_ne,
    exampleSlantHelixSpacelike.normalizedHarmonicCurv_eq_self 1 hη₂_ne]
  have h1 : exampleSlantHelixSpacelike.harmonicCurv 1 1 = 1 := by
    rw [exampleSlantHelixSpacelike.harmonicCurv_one_of_n_eq_two rfl zero_lt_one hη₂_ne,
      exampleCurve_τ_zero, exampleCurve_κ_one]
    norm_num
  have h3 : exampleSlantHelixSpacelike.harmonicCurv 3 1 = -(3 / 4 : ℝ) := by
    have hm := exampleSlantHelixSpacelike.harmonicCurv_V_last_mul zero_lt_one hη₂_ne
    rw [hη₂, exampleSlantHelixSpacelike_η_last] at hm
    change exampleSlantHelixSpacelike.harmonicCurv 3 1 * (4 / 5) = -(3 / 5) at hm
    linarith
  have h4 : exampleSlantHelixSpacelike.harmonicCurv 4 1 = 0 := by
    rw [exampleSlantHelixSpacelike.harmonicCurv_last 1, exampleSlantHelixSpacelike_W,
      exampleCurve_y one_ne_zero, lorentzInner_four, exampleY_def, spacelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [h1, h3, h4, exampleCurve_κ_zero]
  norm_num

/-- Counterexample distinguishing $G_{n+1}$ from $G_{n+2}$ in Theorem 3, Case 5 (line 790): on
`exampleSlantHelixTimelike` ($n = 2$) at $s = 1$, $G_{2+1}(1) = G_3(1) = 9/13 \ne -25/13 =
G_4(1) = G_{2+2}(1)$. -/
theorem erratum_thm3_case5_index_counterexample :
    exampleSlantHelixTimelike.normalizedHarmonicCurv (2 + 1) 1 ≠
      exampleSlantHelixTimelike.normalizedHarmonicCurv (2 + 2) 1 := by
  have hη₂_ne := timelike_eta2_one_ne_zero
  rw [exampleSlantHelixTimelike.normalizedHarmonicCurv_eq_self (2 + 1) hη₂_ne,
    exampleSlantHelixTimelike.normalizedHarmonicCurv_eq_self (2 + 2) hη₂_ne]
  rw [show (2 + 1 : ℕ) = 3 from rfl, show (2 + 2 : ℕ) = 4 from rfl, timelike_H3_one,
    timelike_H4_one]
  norm_num

/-- Counterexample to the omitted $-\mu H_k$ terms in Theorem 3 (eqs. (3.31), (3.33)): on
`exampleSlantHelixNonconstEta2` at $s = 1$ (where $\eta_3 = -3/5$ is constant, $\eta_2(1) = 8/5$,
$\eta_2'(1) = 8/5$, and $\mu(1) = 1$), both $H_1'(1) = 1/2 \ne 1 = H_2(1)$ and $H_2'(1) = 0 \ne
-1 = -H_4(1) + \kappa_1(1) H_1(1) + \tau_1(1) H_3(1)$. -/
theorem erratum_thm3_nonconst_eta2_counterexample :
    deriv (exampleSlantHelixNonconstEta2.harmonicCurv 1) 1 ≠
        exampleSlantHelixNonconstEta2.harmonicCurv 2 1 ∧
      deriv (exampleSlantHelixNonconstEta2.harmonicCurv 2) 1 ≠
        -exampleSlantHelixNonconstEta2.harmonicCurv 4 1 +
          exampleCurve2.κ ⟨0, by omega⟩ 1 *
            exampleSlantHelixNonconstEta2.harmonicCurv 1 1 +
          exampleCurve2.τ ⟨0, by omega⟩ 1 *
            exampleSlantHelixNonconstEta2.harmonicCurv 3 1 := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hη₂ : lorentzInner 2 (exampleCurve2.V ⟨0, by omega⟩ 1)
      exampleSlantHelixNonconstEta2.W = 8 / 5 := by
    rw [exampleSlantHelixNonconstEta2_W, exampleCurve2_V_zero one_ne_zero, lorentzInner_four,
      exampleV1_2_def, spacelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hη₂_ne : lorentzInner 2 (exampleCurve2.V ⟨0, by omega⟩ 1)
      exampleSlantHelixNonconstEta2.W ≠ 0 := by
    rw [hη₂]
    norm_num
  have hH₁ : exampleSlantHelixNonconstEta2.harmonicCurv 1 1 = 1 / 2 := by
    rw [exampleSlantHelixNonconstEta2.harmonicCurv_one 1, hη₂, exampleSlantHelixNonconstEta2_W,
      exampleCurve2_x one_ne_zero, lorentzInner_four, exampleX2_def, spacelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hH₂ : exampleSlantHelixNonconstEta2.harmonicCurv 2 1 = 1 :=
    exampleSlantHelixNonconstEta2.harmonicCurv_two hη₂_ne
  have hH₃ : exampleSlantHelixNonconstEta2.harmonicCurv 3 1 = -(3 / 8 : ℝ) := by
    have hm := exampleSlantHelixNonconstEta2.harmonicCurv_V_last_mul h1 hη₂_ne
    rw [hη₂, exampleSlantHelixNonconstEta2_η_last] at hm
    change exampleSlantHelixNonconstEta2.harmonicCurv 3 1 * (8 / 5) = -(3 / 5) at hm
    linarith
  have hH₄ : exampleSlantHelixNonconstEta2.harmonicCurv 4 1 = -(3 / 4 : ℝ) := by
    rw [exampleSlantHelixNonconstEta2.harmonicCurv_last 1, hη₂, exampleSlantHelixNonconstEta2_W,
      exampleCurve2_y one_ne_zero, lorentzInner_four, exampleY2_def, spacelikeAxis_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hμ : exampleSlantHelixNonconstEta2.harmonicLogDeriv 1 = 1 := by
    rw [VnSlantHelix.harmonicLogDeriv_def, exampleCurve2_κ_zero, exampleCurve2_τ_zero,
      hH₁, hH₃, hH₄]
    norm_num
  have hd1 := exampleSlantHelixNonconstEta2.deriv_harmonicCurv_one h1 hη₂_ne
  have hd2 := exampleSlantHelixNonconstEta2.deriv_harmonicCurv_two h1 hη₂_ne
  rw [hH₂, hμ, hH₁] at hd1
  rw [hd1, hd2, hH₁, hH₂, hH₃, hH₄, exampleCurve2_κ_zero, exampleCurve2_τ_zero]
  constructor <;> norm_num

end Papers.arxiv_2510_20396
