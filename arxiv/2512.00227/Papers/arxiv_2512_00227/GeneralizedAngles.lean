module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Cristian Conde,
   "Semi-inner product and angles in Schatten ideals", arXiv:2512.00227,
   https://arxiv.org/abs/2512.00227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00227.SemiAngles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Generalized `p`-Angles and Mean-Based Angles in Schatten Ideals

Formalization of Subsection 4.2 (*"Different notions of angles in the space `B_p(H)`"*) of
Tamara Bottazzi and Cristian Conde, *"Semi-inner product and angles in Schatten ideals"*
(`arXiv:2512.00227`), together with compiling counterexamples for the compiled TeX errata.

## Main declarations

- `Papers.arxiv_2512_00227.schatten_norm_gateaux_deriv` (Eq. 4.10),
  `Papers.arxiv_2512_00227.gFunction` (Eq. 4.11).
- `Papers.arxiv_2512_00227.milicicAngle` (Eq. 4.12),
  `Papers.arxiv_2512_00227.milicicWeightedAngle` (Eq. 4.13),
  `Papers.arxiv_2512_00227.ggAngle` (Eq. 4.14).
- `Papers.arxiv_2512_00227.pAngle` (`∠_p(X, Y)`, Definition 4.10, Eq. 4.15),
  `Papers.arxiv_2512_00227.pAngle_bounds`,
  `Papers.arxiv_2512_00227.pAngle_symm`,
  `Papers.arxiv_2512_00227.pAngle_smul`,
  `Papers.arxiv_2512_00227.pAngle_eq_pi_div_two_iff`,
  `Papers.arxiv_2512_00227.pAngle_eq_zero_of_normParallel`,
  `Papers.arxiv_2512_00227.pAngle_eq_zero_of_linearDependent`,
  `Papers.arxiv_2512_00227.pAngle_eq_zero_of_not_linearIndependent`,
  `Papers.arxiv_2512_00227.pAngle_le_ggAngle` (Theorem 4.11 (1)--(6)).
- `Papers.arxiv_2512_00227.arccos_modulus_le_pAngle` (Theorem 4.12).
- `Papers.arxiv_2512_00227.weightedPAngle` (`∠_{p, w}(X, Y)`, Eq. 4.16),
  `Papers.arxiv_2512_00227.weightedPAngle_bounds`,
  `Papers.arxiv_2512_00227.weightedPAngle_symm`,
  `Papers.arxiv_2512_00227.ggPAngle` (`∠_{gg, p}(X, Y)`, Eq. 4.17).
- `Papers.arxiv_2512_00227.IsTwoVarMean`,
  `Papers.arxiv_2512_00227.arithMean`, `Papers.arxiv_2512_00227.geomMean`,
  `Papers.arxiv_2512_00227.harmMean`, `Papers.arxiv_2512_00227.quadMean`,
  `Papers.arxiv_2512_00227.hm_le_gm`, `Papers.arxiv_2512_00227.gm_le_am`,
  `Papers.arxiv_2512_00227.am_le_qm`,
  `Papers.arxiv_2512_00227.hm_eq_gm_iff`,
  `Papers.arxiv_2512_00227.gm_eq_am_iff`,
  `Papers.arxiv_2512_00227.am_eq_qm_iff`,
  `Papers.arxiv_2512_00227.meanPAngle` (`∠_{p, M}(X, Y)`, Eq. 4.18),
  `Papers.arxiv_2512_00227.meanPAngle_bounds`,
  `Papers.arxiv_2512_00227.meanPAngle_symm`,
  `Papers.arxiv_2512_00227.meanPAngle_smul`,
  `Papers.arxiv_2512_00227.meanPAngle_anti_of_le`,
  `Papers.arxiv_2512_00227.classical_meanPAngle_chain`,
  `Papers.arxiv_2512_00227.heinzMean`,
  `Papers.arxiv_2512_00227.heinzMean_zero`,
  `Papers.arxiv_2512_00227.heinzMean_one`,
  `Papers.arxiv_2512_00227.heinzMean_half`,
  `Papers.arxiv_2512_00227.geomMean_le_heinzMean_le_arithMean`,
  `Papers.arxiv_2512_00227.heinzPAngle` (`∠_{p, H}(X, Y)`, Eq. 4.19),
  `Papers.arxiv_2512_00227.heinzPAngle_between_pAngle_and_ggPAngle`,
  `Papers.arxiv_2512_00227.isTwoVarMean_arithMean`,
  `Papers.arxiv_2512_00227.isTwoVarMean_geomMean`,
  `Papers.arxiv_2512_00227.isTwoVarMean_quadMean`,
  `Papers.arxiv_2512_00227.isTwoVarMean_heinzMean`.
- `Papers.arxiv_2512_00227.erratum_polar_decomp_counterexample`,
  `Papers.arxiv_2512_00227.erratum_prop48_trace_symmetry_counterexample`,
  `Papers.arxiv_2512_00227.erratum_weighted_angle_denom_counterexample`,
  `Papers.arxiv_2512_00227.erratum_heinz_mean_factor_counterexample`.

## Source correspondence

`Semi_inner_product_in_bp.tex`:
- Subsection 4.2: Eqs. `\eqref{gateaux eq}`--`\eqref{angulo gg}`,
  Definition 4.10 (`\eqref{angulo BC1}`), Theorem 4.11, Theorem 4.12,
  Eqs. `\eqref{angulo abis}`, `\eqref{angulo aa}`, `\eqref{angulopM}`, `\eqref{angulopH}`.

## Formalization Notes

- Proposition 4.8 (`\label{equiv zero trace}`, lines 1047--1069) and Eq. (4.8) (`\label{equiv}`,
  lines 1071--1074) factor `U†` on the right of `|Z|` (writing `|Z| U† = Z†` instead of `U |Z| = Z`,
  and `Z` instead of `Z†` in Eq. (4.8)), which fails when `tr(Z)` is non-real (verified in
  `erratum_prop48_trace_symmetry_counterexample` and repaired in
  `matrix_semiInner_one_symm_tfae` and `matrix_semiInner_one_symm_iff_trace_two_le`).
- Eq. (4.16) (`\eqref{angulo abis}`, line 1310) prints the denominator of `∠_{p, w}(X, Y)` as
  `‖X‖_p^2 + ‖X‖_p^2` instead of `‖X‖_p^2 + ‖Y‖_p^2` (verified in
  `erratum_weighted_angle_denom_counterexample` and repaired in `weightedPAngle`).
- Eq. (4.19) (`\eqref{angulopH}`, lines 1397, 1406--1407) omits the factor `1/2` in the Heinz
  mean `H_t(a, b) = (a^t b^{1-t} + a^{1-t} b^t) / 2` (verified in
  `erratum_heinz_mean_factor_counterexample` and repaired in `heinzMean` / `heinzPAngle`).
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal
open scoped NormedSpace

namespace Papers.arxiv_2512_00227

open TauCeti TauCeti.SchattenEnd

section Subsection42Angles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Right-hand Gâteaux differentiability of the Schatten `p`-norm (Eq. 4.10):**
for `1 < p` and `X ≠ 0`, `lim_{t → 0⁺} (‖X + t Y‖_p - ‖X‖_p) / t = Re([Y, X]_p) / ‖X‖_p`. -/
theorem schatten_norm_gateaux_deriv {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (hX : X ≠ 0) :
    Tendsto (fun t : ℝ ↦ (‖X + (t : ℂ) • Y‖ - ‖X‖) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((semiInner Y X).re / ‖X‖)) :=
  tendsto_gateaux_schatten hp1 X Y hX

/-- **Miličić `g`-functional on `B_p(H)` (Eq. 4.11):** `g(X, Y) = Re([Y, X]_p)`. -/
def gFunction {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  (semiInner Y X).re

/-- **Miličić symmetric angle `∠(X, Y)` (Eq. 4.12):**
`∠(X, Y) = arccos((β_{Y, X} + β_{X, Y}) / 2)`. -/
def milicicAngle {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos ((semiAngleBeta Y X + semiAngleBeta X Y) / 2)

/-- **Miličić norm-weighted angle `∠_g(X, Y)` (Eq. 4.13):**
`∠_g(X, Y) = arccos((‖X‖_p^2 β_{Y, X} + ‖Y‖_p^2 β_{X, Y}) / (‖X‖_p^2 + ‖Y‖_p^2))`. -/
def milicicWeightedAngle {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos ((‖X‖ ^ 2 * semiAngleBeta Y X + ‖Y‖ ^ 2 * semiAngleBeta X Y) /
    (‖X‖ ^ 2 + ‖Y‖ ^ 2))

/-- **Nur--Gunawan `gg`-angle `∠_{gg}(X, Y)` (Eq. 4.14):**
`∠_{gg}(X, Y) = arccos(√(|β_{Y, X}| |β_{X, Y}|))`. -/
def ggAngle {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos (Real.sqrt (|semiAngleBeta Y X| * |semiAngleBeta X Y|))

/-- **Bottazzi--Conde `p`-angle `∠_p(X, Y)` (Definition 4.10, Eq. 4.15):**
`∠_p(X, Y) = arccos((|α_{Y, X}| + |α_{X, Y}|) / 2)`. -/
@[expose] def pAngle {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos ((‖semiAngleAlpha Y X‖ + ‖semiAngleAlpha X Y‖) / 2)

theorem pAngle_def {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) :
    pAngle X Y = Real.arccos ((‖semiAngleAlpha Y X‖ + ‖semiAngleAlpha X Y‖) / 2) :=
  rfl

private lemma avg_norm_semiAngleAlpha_mem_Icc {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    (‖semiAngleAlpha Y X‖ + ‖semiAngleAlpha X Y‖) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := norm_semiAngleAlpha_le_one Y X
  have h2 := norm_semiAngleAlpha_le_one X Y
  exact ⟨by positivity, by linarith⟩

/-- **Range bounds `0 ≤ ∠_p(X, Y) ≤ π / 2` (Theorem 4.11 (1)):**
for all `1 ≤ p` and `X, Y ∈ B_p(H)`, `0 ≤ ∠_p(X, Y) ≤ π / 2`. -/
theorem pAngle_bounds {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    0 ≤ pAngle X Y ∧ pAngle X Y ≤ Real.pi / 2 := by
  obtain ⟨h0, _h1⟩ := avg_norm_semiAngleAlpha_mem_Icc X Y
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [← Real.arccos_zero]
  exact Real.arccos_le_arccos h0

/-- **Symmetry `∠_p(X, Y) = ∠_p(Y, X)` (Theorem 4.11 (2)).** -/
theorem pAngle_symm {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    pAngle X Y = pAngle Y X := by
  simp only [pAngle_def, add_comm]

/-- **Complex scale invariance `∠_p(a X, b Y) = ∠_p(X, Y)` (Theorem 4.11 (3)):**
for `1 < p` and nonzero scalars `a, b : ℂ`, `∠_p(a X, b Y) = ∠_p(X, Y)`. -/
theorem pAngle_smul {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    pAngle (a • X) (b • Y) = pAngle X Y := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hab_pos : 0 < ‖a‖ * ‖b‖ := mul_pos ha_pos hb_pos
  have hba_pos : 0 < ‖b‖ * ‖a‖ := mul_pos hb_pos ha_pos
  have h1 : ‖semiAngleAlpha (b • Y) (a • X)‖ = ‖semiAngleAlpha Y X‖ := by
    rw [semiAngleAlpha_smul hp1 Y X hb ha, norm_mul, norm_div, norm_mul, norm_star,
      Complex.norm_real, Real.norm_of_nonneg hba_pos.le]
    field_simp [ha_pos.ne', hb_pos.ne']
  have h2 : ‖semiAngleAlpha (a • X) (b • Y)‖ = ‖semiAngleAlpha X Y‖ := by
    rw [semiAngleAlpha_smul hp1 X Y ha hb, norm_mul, norm_div, norm_mul, norm_star,
      Complex.norm_real, Real.norm_of_nonneg hab_pos.le]
    field_simp [ha_pos.ne', hb_pos.ne']
  simp only [pAngle_def, h1, h2]

/-- **Right-angle characterization `∠_p(X, Y) = π / 2 ↔ X ⊥_B Y ∧ Y ⊥_B X` (Theorem 4.11 (4)):**
for `1 < p` and `X, Y ∈ B_p(H)`, `∠_p(X, Y) = π / 2` iff `X ⊥_B Y` and `Y ⊥_B X`. -/
theorem pAngle_eq_pi_div_two_iff {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    pAngle X Y = Real.pi / 2 ↔ ((X ⊥_B Y) ∧ (Y ⊥_B X)) := by
  obtain ⟨h0, h1⟩ := avg_norm_semiAngleAlpha_mem_Icc X Y
  rw [pAngle_def, ← Real.arccos_zero,
    Real.arccos_inj (by linarith) h1 (by norm_num) (by norm_num)]
  constructor
  · intro havg
    have hsum0 : ‖semiAngleAlpha Y X‖ + ‖semiAngleAlpha X Y‖ = 0 := by linarith
    have hn1 : 0 ≤ ‖semiAngleAlpha Y X‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖semiAngleAlpha X Y‖ := norm_nonneg _
    have ha1 : semiAngleAlpha Y X = 0 := norm_eq_zero.mp (by linarith)
    have ha2 : semiAngleAlpha X Y = 0 := norm_eq_zero.mp (by linarith)
    exact (semiAngleAlpha_eq_zero_iff_mutual_birkhoffOrthogonal hp1 X Y).mp ⟨ha1, ha2⟩
  · intro horth
    obtain ⟨ha1, ha2⟩ :=
      (semiAngleAlpha_eq_zero_iff_mutual_birkhoffOrthogonal hp1 X Y).mpr horth
    simp [ha1, ha2]

/-- **Parallelism implies `∠_p(X, Y) = 0` (Theorem 4.11 (5), first part):**
for `1 < p` and nonzero `X, Y ∈ B_p(H)`, if `X ∥_N Y` then `∠_p(X, Y) = 0`. -/
theorem pAngle_eq_zero_of_normParallel {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {X Y : SchattenEnd ℂ H p hp} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hpar : X ∥_N Y) :
    pAngle X Y = 0 := by
  have htfae := norm_semiAngleAlpha_eq_one_tfae hp1 hX hY
  have h1 : ‖semiAngleAlpha Y X‖ = 1 := (htfae.out 2 1).mp hpar
  have h4 : ‖semiAngleAlpha X Y‖ = 1 := (htfae.out 2 4).mp hpar
  rw [pAngle_def, h1, h4]
  norm_num

/-- **Linear dependence implies `∠_p(X, Y) = 0` (Theorem 4.11 (5), second part):**
for `1 < p`, `X ≠ 0`, and `Y = a • X` with `a ≠ 0`, `∠_p(X, Y) = 0`. -/
theorem pAngle_eq_zero_of_linearDependent {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {X : SchattenEnd ℂ H p hp} (hX : X ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    pAngle X (a • X) = 0 := by
  rw [show pAngle X (a • X) = pAngle ((1 : ℂ) • X) (a • X) by rw [one_smul],
    pAngle_smul hp1 X X one_ne_zero ha, pAngle_def, semiAngleAlpha_self hX]
  norm_num

/-- **Linear dependence (`¬ LinearIndependent`) implies `∠_p(X, Y) = 0` (Theorem 4.11 (5)):**
for `1 < p` and linearly dependent nonzero `X, Y ∈ B_p(H)`, `∠_p(X, Y) = 0`. -/
theorem pAngle_eq_zero_of_not_linearIndependent {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {X Y : SchattenEnd ℂ H p hp} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hdep : ¬ LinearIndependent ℂ ![X, Y]) :
    pAngle X Y = 0 := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hsum, i, hi⟩ := hdep
  rw [Fin.sum_univ_two] at hsum
  change g 0 • X + g 1 • Y = 0 at hsum
  have hg1 : g 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero, smul_eq_zero] at hsum
    fin_cases i
    · exact hi (hsum.resolve_right hX)
    · exact hi h1
  have hg0 : g 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add, smul_eq_zero] at hsum
    exact hg1 (hsum.resolve_right hY)
  have hYeq : Y = (-(g 0 / g 1)) • X := by
    have h1 : g 1 • Y = (-g 0) • X := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hsum
    calc Y = (g 1)⁻¹ • (g 1 • Y) := (inv_smul_smul₀ hg1 Y).symm
      _ = (g 1)⁻¹ • ((-g 0) • X) := by rw [h1]
      _ = (-(g 0 / g 1)) • X := by
            rw [smul_smul]
            congr 1
            ring
  rw [hYeq]
  exact pAngle_eq_zero_of_linearDependent hp1 hX (neg_ne_zero.mpr (div_ne_zero hg0 hg1))

/-- **Comparison `∠_p(X, Y) ≤ ∠_{gg}(X, Y)` (Theorem 4.11 (6)):**
for all `1 ≤ p` and `X, Y ∈ B_p(H)`, `∠_p(X, Y) ≤ ∠_{gg}(X, Y)`. -/
theorem pAngle_le_ggAngle {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    pAngle X Y ≤ ggAngle X Y := by
  have hβ1 : |semiAngleBeta Y X| ≤ ‖semiAngleAlpha Y X‖ := Complex.abs_re_le_norm _
  have hβ2 : |semiAngleBeta X Y| ≤ ‖semiAngleAlpha X Y‖ := Complex.abs_re_le_norm _
  have hgm_le : Real.sqrt (|semiAngleBeta Y X| * |semiAngleBeta X Y|) ≤
      (‖semiAngleAlpha Y X‖ + ‖semiAngleAlpha X Y‖) / 2 := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := |semiAngleBeta Y X|) (p₂ := |semiAngleBeta X Y|)
      (by norm_num) (by norm_num) (abs_nonneg _) (abs_nonneg _) (by norm_num)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (abs_nonneg _)] at hgm
    linarith
  exact Real.arccos_le_arccos hgm_le

/-- **Modulus lower bound on `∠_p(X, Y)` (Theorem 4.12):**
for `1 < p` and nonzero `X, Y ∈ B_p(H)`,
`arccos(√((β_{|Y†|, |X†|} β_{|Y|, |X|} + β_{|X†|, |Y†|} β_{|X|, |Y|}) / 2)) ≤ ∠_p(X, Y)`. -/
theorem arccos_modulus_le_pAngle {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    Real.arccos (Real.sqrt
      ((semiAngleBeta Y.adjoint.modulus X.adjoint.modulus *
          semiAngleBeta Y.modulus X.modulus +
        semiAngleBeta X.adjoint.modulus Y.adjoint.modulus *
          semiAngleBeta X.modulus Y.modulus) / 2)) ≤
      pAngle X Y := by
  have hcs1 := norm_semiAngleAlpha_sq_le hp1 Y X
  have hcs2 := norm_semiAngleAlpha_sq_le hp1 X Y
  have hqm : (‖semiAngleAlpha Y X‖ + ‖semiAngleAlpha X Y‖) / 2 ≤
      Real.sqrt ((‖semiAngleAlpha Y X‖ ^ 2 + ‖semiAngleAlpha X Y‖ ^ 2) / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (‖semiAngleAlpha Y X‖ - ‖semiAngleAlpha X Y‖)]
  have hsub : Real.sqrt ((‖semiAngleAlpha Y X‖ ^ 2 + ‖semiAngleAlpha X Y‖ ^ 2) / 2) ≤
      Real.sqrt
        ((semiAngleBeta Y.adjoint.modulus X.adjoint.modulus *
            semiAngleBeta Y.modulus X.modulus +
          semiAngleBeta X.adjoint.modulus Y.adjoint.modulus *
            semiAngleBeta X.modulus Y.modulus) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact Real.arccos_le_arccos (hqm.trans hsub)

/-- **Norm-weighted `p`-angle `∠_{p, w}(X, Y)`
(Eq. 4.16, repaired denominator `‖X‖_p^2 + ‖Y‖_p^2`):**
`∠_{p, w}(X, Y) = arccos((‖X‖_p^2 |α_{Y, X}| + ‖Y‖_p^2 |α_{X, Y}|) / (‖X‖_p^2 + ‖Y‖_p^2))`. -/
def weightedPAngle {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos ((‖X‖ ^ 2 * ‖semiAngleAlpha Y X‖ + ‖Y‖ ^ 2 * ‖semiAngleAlpha X Y‖) /
    (‖X‖ ^ 2 + ‖Y‖ ^ 2))

/-- **Range bounds `0 ≤ ∠_{p, w}(X, Y) ≤ π / 2`:**
for all `1 ≤ p` and `X, Y ∈ B_p(H)`, `0 ≤ ∠_{p, w}(X, Y) ≤ π / 2`. -/
theorem weightedPAngle_bounds {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    0 ≤ weightedPAngle X Y ∧ weightedPAngle X Y ≤ Real.pi / 2 := by
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [weightedPAngle, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (by positivity)

/-- **Symmetry `∠_{p, w}(X, Y) = ∠_{p, w}(Y, X)`.** -/
theorem weightedPAngle_symm {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    weightedPAngle X Y = weightedPAngle Y X := by
  rw [weightedPAngle, weightedPAngle,
    add_comm (‖X‖ ^ 2 * ‖semiAngleAlpha Y X‖), add_comm (‖X‖ ^ 2)]

/-- **Geometric-mean `p`-angle `∠_{gg, p}(X, Y)` (Eq. 4.17):**
`∠_{gg, p}(X, Y) = arccos(√(|α_{Y, X}| |α_{X, Y}|))`. -/
def ggPAngle {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos (Real.sqrt (‖semiAngleAlpha Y X‖ * ‖semiAngleAlpha X Y‖))

/-- **Symmetric two-variable mean on `[0, ∞)` (Section 4.2):**
symmetry, monotonicity, boundedness `min a b ≤ M a b ≤ max a b`, idempotence, and continuity. -/
structure IsTwoVarMean (M : ℝ → ℝ → ℝ) : Prop where
  symm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → M a b = M b a
  mono : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → M a₁ b₁ ≤ M a₂ b₂
  bounded : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → min a b ≤ M a b ∧ M a b ≤ max a b
  idemp : ∀ a : ℝ, 0 ≤ a → M a a = a
  continuous : ContinuousOn (fun q : ℝ × ℝ ↦ M q.1 q.2) (Set.Ici 0 ×ˢ Set.Ici 0)

/-- Arithmetic mean `AM(a, b) = (a + b) / 2`. -/
def arithMean (a b : ℝ) : ℝ := (a + b) / 2

/-- Geometric mean `GM(a, b) = √(a b)`. -/
def geomMean (a b : ℝ) : ℝ := Real.sqrt (a * b)

/-- Harmonic mean `HM(a, b) = 2 a b / (a + b)` (totalized to `0` at `(0, 0)`). -/
def harmMean (a b : ℝ) : ℝ := 2 * a * b / (a + b)

/-- Quadratic mean `QM(a, b) = √((a^2 + b^2) / 2)`. -/
def quadMean (a b : ℝ) : ℝ := Real.sqrt ((a ^ 2 + b ^ 2) / 2)

/-- **HM ≤ GM** for nonnegative real numbers. -/
theorem hm_le_gm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmMean a b ≤ geomMean a b := by
  dsimp only [harmMean, geomMean]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  rw [div_le_iff₀ hab]
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := a) (p₂ := b)
    (by norm_num) (by norm_num) ha hb (by norm_num)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ha] at ham
  have hsq : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := Real.mul_self_sqrt (mul_nonneg ha hb)
  nlinarith [Real.sqrt_nonneg (a * b)]

/-- **GM ≤ AM** for nonnegative real numbers. -/
theorem gm_le_am {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    geomMean a b ≤ arithMean a b := by
  dsimp only [geomMean, arithMean]
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := a) (p₂ := b)
    (by norm_num) (by norm_num) ha hb (by norm_num)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ha] at ham
  linarith

/-- **AM ≤ QM** for real numbers. -/
theorem am_le_qm {a b : ℝ} :
    arithMean a b ≤ quadMean a b := by
  dsimp only [arithMean, quadMean]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a - b)]

/-- **Equality case in `HM ≤ GM`:** for positive `a, b`, `HM(a, b) = GM(a, b) ↔ a = b`. -/
theorem hm_eq_gm_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmMean a b = geomMean a b ↔ a = b := by
  constructor
  · intro h
    dsimp only [harmMean, geomMean] at h
    have hab : 0 < a + b := add_pos ha hb
    have hgm : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
    rw [div_eq_iff hab.ne'] at h
    have hsq : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
      Real.mul_self_sqrt (mul_nonneg ha.le hb.le)
    have h2 : 2 * Real.sqrt (a * b) = a + b := by nlinarith
    have hdiff : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by
      rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, mul_assoc, ← Real.sqrt_mul ha.le]
      linarith
    exact (Real.sqrt_inj ha.le hb.le).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro rfl
    dsimp only [harmMean, geomMean]
    rw [Real.sqrt_mul_self ha.le]
    field_simp
    ring

/-- **Equality case in `GM ≤ AM`:** for nonnegative `a, b`, `GM(a, b) = AM(a, b) ↔ a = b`. -/
theorem gm_eq_am_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    geomMean a b = arithMean a b ↔ a = b := by
  constructor
  · intro h
    dsimp only [geomMean, arithMean] at h
    have hdiff : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by
      rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
      linarith
    exact (Real.sqrt_inj ha hb).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro rfl
    dsimp only [geomMean, arithMean]
    rw [Real.sqrt_mul_self ha]
    ring

/-- **Equality case in `AM ≤ QM`:** for nonnegative `a, b`, `AM(a, b) = QM(a, b) ↔ a = b`. -/
theorem am_eq_qm_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    arithMean a b = quadMean a b ↔ a = b := by
  constructor
  · intro h
    dsimp only [arithMean, quadMean] at h
    have hsq := congrArg (· ^ 2) h
    have hnonneg : 0 ≤ (a ^ 2 + b ^ 2) / 2 := by positivity
    rw [Real.sq_sqrt hnonneg] at hsq
    have hdiff : (a - b) ^ 2 = 0 := by
      rw [sub_sq]
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  · rintro rfl
    dsimp only [arithMean, quadMean]
    rw [show (a ^ 2 + a ^ 2) / 2 = a ^ 2 by ring, Real.sqrt_sq ha]
    ring

/-- **Mean-based `p`-angle `∠_{p, M}(X, Y)` (Eq. 4.18):**
`∠_{p, M}(X, Y) = arccos(M(|α_{Y, X}|, |α_{X, Y}|))`. -/
def meanPAngle (M : ℝ → ℝ → ℝ) {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  Real.arccos (M ‖semiAngleAlpha Y X‖ ‖semiAngleAlpha X Y‖)

/-- **Fundamental properties of `∠_{p, M}(X, Y)` for any two-variable mean `M`:**
range `[0, π/2]`, symmetry, complex scale invariance, and antitonicity in `M`. -/
theorem meanPAngle_bounds {M : ℝ → ℝ → ℝ} (hM : IsTwoVarMean M)
    {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) :
    0 ≤ meanPAngle M X Y ∧ meanPAngle M X Y ≤ Real.pi / 2 := by
  obtain ⟨hmin, _hmax⟩ := hM.bounded ‖semiAngleAlpha Y X‖ ‖semiAngleAlpha X Y‖
    (norm_nonneg _) (norm_nonneg _)
  have h0 : 0 ≤ M ‖semiAngleAlpha Y X‖ ‖semiAngleAlpha X Y‖ :=
    (le_min (norm_nonneg _) (norm_nonneg _)).trans hmin
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [← Real.arccos_zero]
  exact Real.arccos_le_arccos h0

theorem meanPAngle_symm {M : ℝ → ℝ → ℝ} (hM : IsTwoVarMean M)
    {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) :
    meanPAngle M X Y = meanPAngle M Y X := by
  simp only [meanPAngle, hM.symm ‖semiAngleAlpha Y X‖ ‖semiAngleAlpha X Y‖
    (norm_nonneg _) (norm_nonneg _)]

theorem meanPAngle_smul (M : ℝ → ℝ → ℝ) {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    meanPAngle M (a • X) (b • Y) = meanPAngle M X Y := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hab_pos : 0 < ‖a‖ * ‖b‖ := mul_pos ha_pos hb_pos
  have hba_pos : 0 < ‖b‖ * ‖a‖ := mul_pos hb_pos ha_pos
  have h1 : ‖semiAngleAlpha (b • Y) (a • X)‖ = ‖semiAngleAlpha Y X‖ := by
    rw [semiAngleAlpha_smul hp1 Y X hb ha, norm_mul, norm_div, norm_mul, norm_star,
      Complex.norm_real, Real.norm_of_nonneg hba_pos.le]
    field_simp [ha_pos.ne', hb_pos.ne']
  have h2 : ‖semiAngleAlpha (a • X) (b • Y)‖ = ‖semiAngleAlpha X Y‖ := by
    rw [semiAngleAlpha_smul hp1 X Y ha hb, norm_mul, norm_div, norm_mul, norm_star,
      Complex.norm_real, Real.norm_of_nonneg hab_pos.le]
    field_simp [ha_pos.ne', hb_pos.ne']
  simp only [meanPAngle, h1, h2]

theorem meanPAngle_anti_of_le {M₁ M₂ : ℝ → ℝ → ℝ}
    {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp)
    (hle : M₁ ‖semiAngleAlpha Y X‖ ‖semiAngleAlpha X Y‖ ≤
      M₂ ‖semiAngleAlpha Y X‖ ‖semiAngleAlpha X Y‖) :
    meanPAngle M₂ X Y ≤ meanPAngle M₁ X Y :=
  Real.arccos_le_arccos hle

/-- **Hierarchy of classical mean `p`-angles:**
`∠_{p, QM}(X, Y) ≤ ∠_p(X, Y) = ∠_{p, AM}(X, Y) ≤ ∠_{gg, p}(X, Y) = ∠_{p, GM}(X, Y)`
`≤ ∠_{p, HM}(X, Y)`. -/
theorem classical_meanPAngle_chain {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    meanPAngle quadMean X Y ≤ pAngle X Y ∧
      pAngle X Y = meanPAngle arithMean X Y ∧
      pAngle X Y ≤ ggPAngle X Y ∧
      ggPAngle X Y = meanPAngle geomMean X Y ∧
      ggPAngle X Y ≤ meanPAngle harmMean X Y := by
  set a := ‖semiAngleAlpha Y X‖
  set b := ‖semiAngleAlpha X Y‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨?_, rfl, ?_, rfl, ?_⟩
  · exact Real.arccos_le_arccos am_le_qm
  · exact Real.arccos_le_arccos (gm_le_am ha hb)
  · exact Real.arccos_le_arccos (hm_le_gm ha hb)

/-- **Normalized Heinz mean `H_t(a, b) = (a^t b^{1-t} + a^{1-t} b^t) / 2` (Bhatia, Eq. 4.19):**
interpolates between `H_0 = H_1 = AM` and `H_{1/2} = GM` for `t ∈ [0, 1]`. -/
def heinzMean (t a b : ℝ) : ℝ :=
  (a ^ t * b ^ (1 - t) + a ^ (1 - t) * b ^ t) / 2

theorem heinzMean_zero {a b : ℝ} :
    heinzMean 0 a b = arithMean a b := by
  simp [heinzMean, arithMean, Real.rpow_zero, Real.rpow_one, add_comm]

theorem heinzMean_one {a b : ℝ} :
    heinzMean 1 a b = arithMean a b := by
  simp [heinzMean, arithMean, Real.rpow_zero, Real.rpow_one]

theorem heinzMean_half {a b : ℝ} (ha : 0 ≤ a) :
    heinzMean (1 / 2) a b = geomMean a b := by
  dsimp only [heinzMean, geomMean]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul ha]
  ring

/-- **Bhatia's Heinz mean interpolation `GM(a, b) ≤ H_t(a, b) ≤ AM(a, b)` for `t ∈ [0, 1]`:**
proved via AM--GM for `GM ≤ H_t` and weighted Young's inequality for `H_t ≤ AM`. -/
theorem geomMean_le_heinzMean_le_arithMean {t a b : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    geomMean a b ≤ heinzMean t a b ∧ heinzMean t a b ≤ arithMean a b := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  constructor
  · dsimp only [geomMean, heinzMean]
    have hprod : (a ^ t * b ^ (1 - t)) * (a ^ (1 - t) * b ^ t) = a * b := by
      calc (a ^ t * b ^ (1 - t)) * (a ^ (1 - t) * b ^ t)
          = (a ^ t * a ^ (1 - t)) * (b ^ (1 - t) * b ^ t) := by ring
        _ = a ^ (t + (1 - t)) * b ^ ((1 - t) + t) := by
              rw [← Real.rpow_add' ha (by linarith), ← Real.rpow_add' hb (by linarith)]
        _ = a * b := by simp
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := a ^ t * b ^ (1 - t)) (p₂ := a ^ (1 - t) * b ^ t)
      (by norm_num) (by norm_num)
      (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
      (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
      (by norm_num)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)), hprod] at ham
    linarith
  · dsimp only [heinzMean, arithMean]
    have h1 := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := t) (w₂ := 1 - t) (p₁ := a) (p₂ := b) ht0 h1t ha hb (by linarith)
    have h2 := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 - t) (w₂ := t) (p₁ := a) (p₂ := b) h1t ht0 ha hb (by linarith)
    linarith

/-- **Heinz-mean `p`-angle `∠_{p, H}(X, Y)` (Eq. 4.19):**
`∠_{p, H}(X, Y) = arccos(H_t(|α_{Y, X}|, |α_{X, Y}|))`. -/
def heinzPAngle (t : ℝ) {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) : ℝ :=
  meanPAngle (heinzMean t) X Y

/-- **Comparison `∠_p(X, Y) ≤ ∠_{p, H}(X, Y) ≤ ∠_{gg, p}(X, Y)` for `t ∈ [0, 1]`:**
by antitonicity of `arccos` and Bhatia's inequality `GM ≤ H_t ≤ AM`. -/
theorem heinzPAngle_between_pAngle_and_ggPAngle {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {p : ℝ} {hp : 1 ≤ p} (X Y : SchattenEnd ℂ H p hp) :
    pAngle X Y ≤ heinzPAngle t X Y ∧ heinzPAngle t X Y ≤ ggPAngle X Y := by
  obtain ⟨hgm, ham⟩ := geomMean_le_heinzMean_le_arithMean ht0 ht1
    (norm_nonneg (semiAngleAlpha Y X)) (norm_nonneg (semiAngleAlpha X Y))
  exact ⟨Real.arccos_le_arccos ham, Real.arccos_le_arccos hgm⟩

private lemma bounded_of_mono_idemp {M : ℝ → ℝ → ℝ}
    (hmono : ∀ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → M a₁ b₁ ≤ M a₂ b₂)
    (hidemp : ∀ a : ℝ, 0 ≤ a → M a a = a)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ M a b ∧ M a b ≤ max a b := by
  have hmin : 0 ≤ min a b := le_min ha hb
  have hmax : 0 ≤ max a b := le_max_of_le_left ha
  refine ⟨?_, ?_⟩
  · calc min a b = M (min a b) (min a b) := (hidemp _ hmin).symm
      _ ≤ M a b := hmono _ a _ b hmin (min_le_left a b) hmin (min_le_right a b)
  · calc M a b ≤ M (max a b) (max a b) :=
          hmono a _ b _ ha (le_max_left a b) hb (le_max_right a b)
      _ = max a b := hidemp _ hmax

/-- **Non-vacuity witness:** the arithmetic mean `AM` is a symmetric two-variable mean. -/
theorem isTwoVarMean_arithMean : IsTwoVarMean arithMean := by
  have hmono : ∀ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → arithMean a₁ b₁ ≤ arithMean a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ _ ha _ hb
    dsimp only [arithMean]
    linarith
  have hidemp : ∀ a : ℝ, 0 ≤ a → arithMean a a = a := by
    intro a _
    dsimp only [arithMean]
    ring
  refine ⟨fun a b _ _ ↦ by simp only [arithMean, add_comm], hmono,
    fun a b ha hb ↦ bounded_of_mono_idemp hmono hidemp ha hb, hidemp, ?_⟩
  exact ((continuous_fst.add continuous_snd).div_const 2).continuousOn

/-- **Non-vacuity witness:** the geometric mean `GM` is a symmetric two-variable mean. -/
theorem isTwoVarMean_geomMean : IsTwoVarMean geomMean := by
  have hmono : ∀ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → geomMean a₁ b₁ ≤ geomMean a₂ b₂ :=
    fun _ _ _ _ ha₁ ha hb₁ hb ↦
      Real.sqrt_le_sqrt (mul_le_mul ha hb hb₁ (ha₁.trans ha))
  have hidemp : ∀ a : ℝ, 0 ≤ a → geomMean a a = a :=
    fun a ha ↦ Real.sqrt_mul_self ha
  refine ⟨fun a b _ _ ↦ by simp only [geomMean, mul_comm], hmono,
    fun a b ha hb ↦ bounded_of_mono_idemp hmono hidemp ha hb, hidemp, ?_⟩
  exact (continuous_fst.mul continuous_snd).sqrt.continuousOn

/-- **Non-vacuity witness:** the quadratic mean `QM` is a symmetric two-variable mean. -/
theorem isTwoVarMean_quadMean : IsTwoVarMean quadMean := by
  have hmono : ∀ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → quadMean a₁ b₁ ≤ quadMean a₂ b₂ :=
    fun _ _ _ _ _ _ _ _ ↦ Real.sqrt_le_sqrt (by nlinarith)
  have hidemp : ∀ a : ℝ, 0 ≤ a → quadMean a a = a := by
    intro a ha
    dsimp only [quadMean]
    rw [show (a ^ 2 + a ^ 2) / 2 = a ^ 2 by ring, Real.sqrt_sq ha]
  refine ⟨fun a b _ _ ↦ by simp only [quadMean, add_comm], hmono,
    fun a b ha hb ↦ bounded_of_mono_idemp hmono hidemp ha hb, hidemp, ?_⟩
  exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const 2).sqrt.continuousOn

/-- **Non-vacuity witness:** the normalized Heinz mean `H_t` (`t ∈ [0, 1]`) is a symmetric
two-variable mean. -/
theorem isTwoVarMean_heinzMean {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTwoVarMean (heinzMean t) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hmono : ∀ a₁ a₂ b₁ b₂ : ℝ,
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
        heinzMean t a₁ b₁ ≤ heinzMean t a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha₁ ha hb₁ hb
    dsimp only [heinzMean]
    have hterm1 : a₁ ^ t * b₁ ^ (1 - t) ≤ a₂ ^ t * b₂ ^ (1 - t) :=
      mul_le_mul (Real.rpow_le_rpow ha₁ ha ht0) (Real.rpow_le_rpow hb₁ hb h1t)
        (Real.rpow_nonneg hb₁ _) (Real.rpow_nonneg (ha₁.trans ha) _)
    have hterm2 : a₁ ^ (1 - t) * b₁ ^ t ≤ a₂ ^ (1 - t) * b₂ ^ t :=
      mul_le_mul (Real.rpow_le_rpow ha₁ ha h1t) (Real.rpow_le_rpow hb₁ hb ht0)
        (Real.rpow_nonneg hb₁ _) (Real.rpow_nonneg (ha₁.trans ha) _)
    linarith
  have hidemp : ∀ a : ℝ, 0 ≤ a → heinzMean t a a = a := by
    intro a ha
    dsimp only [heinzMean]
    have h1 : a ^ t * a ^ (1 - t) = a := by
      rw [← Real.rpow_add' ha (by linarith)]
      simp
    have h2 : a ^ (1 - t) * a ^ t = a := by
      rw [← Real.rpow_add' ha (by linarith)]
      simp
    rw [h1, h2]
    ring
  refine ⟨fun a b _ _ ↦ by dsimp only [heinzMean]; ring, hmono,
    fun a b ha hb ↦ bounded_of_mono_idemp hmono hidemp ha hb, hidemp, ?_⟩
  have hc1 : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ t) :=
    (Real.continuous_rpow_const ht0).comp continuous_fst
  have hc2 : Continuous (fun q : ℝ × ℝ ↦ q.2 ^ (1 - t)) :=
    (Real.continuous_rpow_const h1t).comp continuous_snd
  have hc3 : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ (1 - t)) :=
    (Real.continuous_rpow_const h1t).comp continuous_fst
  have hc4 : Continuous (fun q : ℝ × ℝ ↦ q.2 ^ t) :=
    (Real.continuous_rpow_const ht0).comp continuous_snd
  exact (((hc1.mul hc2).add (hc3.mul hc4)).div_const 2).continuousOn

end Subsection42Angles

section CompiledSourceErrataCounterexamples

/-- Rank-one matrix unit `|e_i⟩⟨e_j|` on `EuclideanSpace ℂ (Fin 2)`. -/
def basis2Op (i j : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  (innerSL ℂ (e j)).smulRight (e i)

private lemma basis2Op_apply (i j k : Fin 2) :
    basis2Op i j (EuclideanSpace.basisFun (Fin 2) ℂ k) =
      if j = k then EuclideanSpace.basisFun (Fin 2) ℂ i else 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  change (innerSL ℂ (e j)).smulRight (e i) (e k) = if j = k then e i else 0
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  by_cases hjk : j = k
  · subst hjk
    simp [e.orthonormal.1 j]
  · simp [e.orthonormal.2 hjk, hjk]

private lemma clm_fin2_ext
    {A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (h0 : A (EuclideanSpace.basisFun (Fin 2) ℂ 0) = B (EuclideanSpace.basisFun (Fin 2) ℂ 0))
    (h1 : A (EuclideanSpace.basisFun (Fin 2) ℂ 1) = B (EuclideanSpace.basisFun (Fin 2) ℂ 1)) :
    A = B := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  ext x
  rw [← e.sum_repr x]
  simp only [Fin.sum_univ_two, map_add, map_smul]
  dsimp only [e]
  rw [h0, h1]

private lemma vec_fin_ext
    {u v : EuclideanSpace ℂ (Fin 2)}
    (h : ∀ k : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, u⟫_ℂ =
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, v⟫_ℂ) :
    u = v := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  apply e.repr.injective
  ext k
  rw [e.repr_apply_apply, e.repr_apply_apply]
  exact h k

private lemma basis2Op_adjoint (i j : Fin 2) :
    (basis2Op i j)† = basis2Op j i := by
  have horth := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  refine clm_fin2_ext ?_ ?_
  · refine vec_fin_ext fun k ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [basis2Op_apply]
    split_ifs with h1 h2 h2
    · subst h1; subst h2
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        horth.1, horth.1]
    · rw [horth.2 h2, inner_zero_right]
    · rw [inner_zero_left, horth.2 (Ne.symm h1)]
    · simp
  · refine vec_fin_ext fun k ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [basis2Op_apply]
    split_ifs with h1 h2 h2
    · subst h1; subst h2
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        horth.1, horth.1]
    · rw [horth.2 h2, inner_zero_right]
    · rw [inner_zero_left, horth.2 (Ne.symm h1)]
    · simp

private lemma basis2Op_diag_nonneg (i : Fin 2) :
    0 ≤ basis2Op i i := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [ContinuousLinearMap.coe_coe, basis2Op, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_left, inner_smul_right, starRingEnd_apply]
    rw [Complex.star_def, inner_conj_symm, mul_comm]
  · intro x
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, basis2Op,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
      Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    positivity

private lemma fin2_mem_traceClass
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).finiteSubmodule := by
  rw [← OperatorIdealFamily.schatten_one]
  exact mem_schatten_of_finiteRank 1 le_rfl inferInstance

/-- **Counterexample to printed Eq. (2.1) (`U^* U X = X`):**
on `H = EuclideanSpace ℂ (Fin 2)`, the nilpotent Jordan block `X = !![0, 1; 0, 0]` has modulus
`!|X| = !![0, 0; 0, 1]` and partial isometry `U = X` satisfying `U ∘L |X| = X`, yet
`U† ∘L U ∘L X = 0 ≠ X` (whereas `U ∘L U† ∘L X = X`). -/
theorem erratum_polar_decomp_counterexample :
    ∃ (X U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      U.IsPartialIsometry ∧ U ∘L X.modulus = X ∧
        U† ∘L U ∘L X ≠ X ∧ U ∘L U† ∘L X = X := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := basis2Op 0 1
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := basis2Op 1 1
  have hX0 : X (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
    dsimp only [X]; rw [basis2Op_apply]; simp
  have hX1 : X (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
    dsimp only [X]; rw [basis2Op_apply]; simp
  have hX_adj : X† = basis2Op 1 0 := basis2Op_adjoint 0 1
  have hXa0 : (X†) (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    rw [hX_adj, basis2Op_apply]; simp
  have hXa1 : (X†) (EuclideanSpace.basisFun (Fin 2) ℂ 1) = 0 := by
    rw [hX_adj, basis2Op_apply]; simp
  have hP0 : P (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
    dsimp only [P]; rw [basis2Op_apply]; simp
  have hP1 : P (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    dsimp only [P]; rw [basis2Op_apply]; simp
  have hP_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp (basis2Op_diag_nonneg 1)
  have hPP : P ∘L P = P := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hP0, hP1, map_zero]
  have hXX : X† ∘L X = P := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hX0, hX1, hXa0, hP0, hP1, map_zero]
  have hmod_eq : X.modulus = P := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨hP_pos, ?_⟩).symm
    rw [hPP, hXX]
  have hXP : X ∘L P = X := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hX0, hX1, hP0, hP1, map_zero]
  have hX_pi : X.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff, hXX, hXP]
  refine ⟨X, X, hX_pi, by rw [hmod_eq, hXP], ?_, ?_⟩
  · intro heq
    have h1 : (X† ∘L X ∘L X) (e 1) = X (e 1) :=
      congrFun (congrArg DFunLike.coe heq) (e 1)
    dsimp only [e] at h1
    simp only [ContinuousLinearMap.comp_apply, hX0, hX1, map_zero] at h1
    have hnorm := congrArg norm h1
    simp at hnorm
  · refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hX0, hX1, hXa0, map_zero]

/-- **Counterexample to printed Eq. (4.16) (`‖X‖_p^2 + ‖X‖_p^2` in denominator):**
for `X = diag(1, 0)` and `Y = diag(2, 0)` in `M_2(ℂ)` (`p = 2`), `‖X‖_2 = 1`, `‖Y‖_2 = 2`,
and `|α_{Y, X}| = |α_{X, Y}| = 1`, so the printed fraction
`(‖X‖_2^2 |α_{Y, X}| + ‖Y‖_2^2 |α_{X, Y}|) / (‖X‖_2^2 + ‖X‖_2^2) = 5 / 2 > 1`
lies outside `[-1, 1]`, whereas the repaired denominator `‖X‖_2^2 + ‖Y‖_2^2 = 5` yields `1`. -/
theorem erratum_weighted_angle_denom_counterexample :
    ∃ (X Y : SchattenEnd ℂ (EuclideanSpace ℂ (Fin 2)) 2 one_le_two),
      1 < (‖X‖ ^ 2 * ‖semiAngleAlpha Y X‖ + ‖Y‖ ^ 2 * ‖semiAngleAlpha X Y‖) /
        (‖X‖ ^ 2 + ‖X‖ ^ 2) ∧
      (‖X‖ ^ 2 * ‖semiAngleAlpha Y X‖ + ‖Y‖ ^ 2 * ‖semiAngleAlpha X Y‖) /
        (‖X‖ ^ 2 + ‖Y‖ ^ 2) = 1 := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let X : SchattenEnd ℂ H₂ 2 one_le_two :=
    ⟨basis2Op 0 0, mem_schatten_of_finiteRank 2 one_le_two inferInstance⟩
  let Y : SchattenEnd ℂ H₂ 2 one_le_two := (2 : ℂ) • X
  have hX_norm : ‖X‖ = 1 := by
    have h0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by
      simp
    rw [SchattenSpace.norm_def]
    dsimp only [X, basis2Op]
    rw [TauCeti.gauge_schatten_smulRight]
    simp [h0]
  have hX_ne : X ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hX_norm
    exact zero_ne_one hX_norm
  have hY_norm : ‖Y‖ = 2 := by
    simp [Y, norm_smul, hX_norm]
  have ha1 : ‖semiAngleAlpha Y X‖ = 1 := by
    rw [← one_smul ℂ X, semiAngleAlpha_smul one_lt_two X X (by norm_num) one_ne_zero,
      semiAngleAlpha_self hX_ne]
    simp
  have ha2 : ‖semiAngleAlpha X Y‖ = 1 := by
    rw [← one_smul ℂ X, semiAngleAlpha_smul one_lt_two X X one_ne_zero (by norm_num),
      semiAngleAlpha_self hX_ne]
    simp
  refine ⟨X, Y, ?_, ?_⟩
  · rw [hX_norm, hY_norm, ha1, ha2]
    norm_num
  · rw [hX_norm, hY_norm, ha1, ha2]
    norm_num

/-- **Counterexample to unnormalized Heinz mean `a^t b^{1-t} + a^{1-t} b^t` in Eq. (4.19):**
at `a = b = 1` and `t = 1/2`, `1^{1/2} * 1^{1/2} + 1^{1/2} * 1^{1/2} = 2 > 1 = AM(1, 1) = GM(1, 1)`,
whereas `heinzMean (1 / 2) 1 1 = 1 = geomMean 1 1 = arithMean 1 1`. -/
theorem erratum_heinz_mean_factor_counterexample :
    (1 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) +
      (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) = 2 ∧
    heinzMean (1 / 2) 1 1 = 1 ∧
    arithMean 1 1 = 1 ∧
    geomMean 1 1 = 1 := by
  refine ⟨?_, ?_, by norm_num [arithMean], by norm_num [geomMean]⟩
  · simp [Real.one_rpow]; norm_num
  · simp [heinzMean, Real.one_rpow]

/-- **Counterexample to printed Proposition 4.8 and Eq. (4.8) (`|Z| U† = Z†` vs. `U |Z| = Z`):**
on `H = EuclideanSpace ℂ (Fin 2)` at `p = 2`, the invertible unitary operator
`Z = diag(i, 1)` has strictly positive modulus `|Z| = I`, partial isometry `U = Z`, and
Hilbert--Schmidt norm `‖Z‖_2 = √2`, satisfying `U ∘L |Z| = Z`,
`(2^{2/2 - 1} |Z| - ‖Z‖_2^{2 - 2} |Z|^{2 - 1}) U† = 0`, and
`(2^{2/2 - 1} I - ‖Z‖_2^{2 - 2} |Z|^{2 - 2}) Z = 0`, yet
`[Z, I]_2 = 1 + i ≠ 1 - i = [I, Z]_2`. -/
theorem erratum_prop48_trace_symmetry_counterexample :
    let H₂ := EuclideanSpace ℂ (Fin 2)
    let P₀ : H₂ →L[ℂ] H₂ := basis2Op 0 0
    let P₁ : H₂ →L[ℂ] H₂ := basis2Op 1 1
    let Z_op : H₂ →L[ℂ] H₂ := Complex.I • P₀ + P₁
    let Z : SchattenEnd ℂ H₂ 2 one_le_two :=
      ⟨Z_op, mem_schatten_of_finiteRank 2 one_le_two inferInstance⟩
    Z_op.IsPartialIsometry ∧
      Z_op ∘L Z_op.modulus = Z_op ∧
      ((((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) : ℝ) : ℂ) • Z_op.modulus -
          ((‖Z‖ ^ ((2 : ℝ) - 2) : ℝ) : ℂ) •
            (Z_op.modulus ^ ((2 : ℝ) - 1))) ∘L (Z_op†) = 0 ∧
      ((((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) : ℝ) : ℂ) • (1 : H₂ →L[ℂ] H₂) -
          ((‖Z‖ ^ ((2 : ℝ) - 2) : ℝ) : ℂ) •
            (Z_op.modulus ^ ((2 : ℝ) - 2))) ∘L Z_op = 0 ∧
      semiInner Z (one H₂ 2 one_le_two) = 1 + Complex.I ∧
      semiInner (one H₂ 2 one_le_two) Z = 1 - Complex.I ∧
      semiInner Z (one H₂ 2 one_le_two) ≠ semiInner (one H₂ 2 one_le_two) Z := by
  intro H₂ P₀ P₁ Z_op Z
  have hP0_0 : P₀ (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
    dsimp only [P₀]; rw [basis2Op_apply]; simp
  have hP0_1 : P₀ (EuclideanSpace.basisFun (Fin 2) ℂ 1) = 0 := by
    dsimp only [P₀]; rw [basis2Op_apply]; simp
  have hP1_0 : P₁ (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
    dsimp only [P₁]; rw [basis2Op_apply]; simp
  have hP1_1 : P₁ (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    dsimp only [P₁]; rw [basis2Op_apply]; simp
  have hP0_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp (basis2Op_diag_nonneg 0)
  have hP1_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp (basis2Op_diag_nonneg 1)
  have hP0_sa : IsSelfAdjoint P₀ := hP0_pos.isSelfAdjoint
  have hP1_sa : IsSelfAdjoint P₁ := hP1_pos.isSelfAdjoint
  have hP0_idem : P₀ ∘L P₀ = P₀ := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hP0_0, hP0_1, map_zero]
  have hP1_idem : P₁ ∘L P₁ = P₁ := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hP1_0, hP1_1, map_zero]
  have hP01 : P₀ ∘L P₁ = 0 := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hP0_1, hP1_0, hP1_1, map_zero, zero_apply]
  have hP10 : P₁ ∘L P₀ = 0 := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, hP0_0, hP0_1, hP1_0, map_zero, zero_apply]
  have hP_sum : P₀ + P₁ = (1 : H₂ →L[ℂ] H₂) := by
    refine clm_fin2_ext ?_ ?_ <;>
      simp only [add_apply, one_apply_eq_self, hP0_0, hP0_1, hP1_0, hP1_1, add_zero, zero_add]
  have hZ_adj : Z_op† = (-Complex.I) • P₀ + P₁ := by
    have h1 : ContinuousLinearMap.adjoint (Complex.I • P₀) =
        star Complex.I • ContinuousLinearMap.adjoint P₀ := star_smul Complex.I P₀
    dsimp only [Z_op]
    rw [map_add, h1, hP0_sa.adjoint_eq, hP1_sa.adjoint_eq, Complex.star_def, Complex.conj_I]
  have hZZ : Z_op† ∘L Z_op = (1 : H₂ →L[ℂ] H₂) := by
    rw [hZ_adj]
    dsimp only [Z_op]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, hP0_idem, hP01, hP10, hP1_idem,
      smul_zero, smul_zero, add_zero, zero_add, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, hP_sum]
  have h1_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (zero_le_one : (0 : H₂ →L[ℂ] H₂) ≤ 1)
  have hmod_eq : Z_op.modulus = 1 := by
    refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨h1_pos, ?_⟩).symm
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.one_def,
      hZZ]
  have hUZ : Z_op ∘L Z_op.modulus = Z_op := by
    rw [hmod_eq, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hZ_pi : Z_op.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff, hZZ,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have htr_P0 : P₀.operatorTrace = 1 := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (fin2_mem_traceClass P₀) (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis,
      tsum_fintype, Fin.sum_univ_two]
    simp only [OrthonormalBasis.coe_toHilbertBasis, hP0_0, hP0_1, inner_zero_right, add_zero]
    rw [inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0]
    simp
  have htr_P1 : P₁.operatorTrace = 1 := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (fin2_mem_traceClass P₁) (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis,
      tsum_fintype, Fin.sum_univ_two]
    simp only [OrthonormalBasis.coe_toHilbertBasis, hP1_0, hP1_1, inner_zero_right, zero_add]
    rw [inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 1]
    simp
  have htr_Z : Z_op.operatorTrace = 1 + Complex.I := by
    let Pc0 : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H₂ H₂).Carrier :=
      ⟨P₀, fin2_mem_traceClass P₀⟩
    let Pc1 : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H₂ H₂).Carrier :=
      ⟨P₁, fin2_mem_traceClass P₁⟩
    have h1 : TauCeti.traceClassTraceCLM ℂ H₂ (Complex.I • Pc0 + Pc1) =
        Complex.I • TauCeti.traceClassTraceCLM ℂ H₂ Pc0 +
          TauCeti.traceClassTraceCLM ℂ H₂ Pc1 := by
      rw [map_add, map_smul]
    rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
      TauCeti.traceClassTraceCLM_apply, smul_eq_mul, htr_P0, htr_P1, mul_one] at h1
    calc Z_op.operatorTrace = Complex.I + 1 := h1
      _ = 1 + Complex.I := add_comm _ _
  have htr_Z_adj : (Z_op†).operatorTrace = 1 - Complex.I := by
    rw [hZ_adj]
    let Pc0 : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H₂ H₂).Carrier :=
      ⟨P₀, fin2_mem_traceClass P₀⟩
    let Pc1 : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H₂ H₂).Carrier :=
      ⟨P₁, fin2_mem_traceClass P₁⟩
    have h1 : TauCeti.traceClassTraceCLM ℂ H₂ ((-Complex.I) • Pc0 + Pc1) =
        (-Complex.I) • TauCeti.traceClassTraceCLM ℂ H₂ Pc0 +
          TauCeti.traceClassTraceCLM ℂ H₂ Pc1 := by
      rw [map_add, map_smul]
    rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
      TauCeti.traceClassTraceCLM_apply, smul_eq_mul, htr_P0, htr_P1, mul_one] at h1
    calc ((-Complex.I) • P₀ + P₁).operatorTrace = -Complex.I + 1 := h1
      _ = 1 - Complex.I := by ring
  have hsemi_ZI : semiInner Z (one H₂ 2 one_le_two) = 1 + Complex.I := by
    rw [semiInner_one_right one_lt_two]
    have h22 : (2 : ℝ) - 2 = 0 := by norm_num
    rw [h22, Real.rpow_zero, Complex.ofReal_one, one_mul]
    exact htr_Z
  have hsemi_IZ : semiInner (one H₂ 2 one_le_two) Z = 1 - Complex.I := by
    rw [semiInner_two_eq_hilbertSchmidtInner,
      ← ContinuousLinearMap.operatorTrace_adjoint_comp, toContinuousLinearMap_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    exact htr_Z_adj
  have h1_nn : (0 : H₂ →L[ℂ] H₂) ≤ 1 := zero_le_one
  refine ⟨hZ_pi, hUZ, ?_, ?_, hsemi_ZI, hsemi_IZ, ?_⟩
  · have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have h22 : (2 : ℝ) - 2 = 0 := by norm_num
    have h2div : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [h21, h22, h2div, hmod_eq, Real.rpow_zero, Real.rpow_zero,
      CFC.rpow_one (ha := h1_nn) (1 : H₂ →L[ℂ] H₂), sub_self, ContinuousLinearMap.zero_comp]
  · have h22 : (2 : ℝ) - 2 = 0 := by norm_num
    have h2div : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [h22, h2div, hmod_eq, Real.rpow_zero, Real.rpow_zero,
      CFC.rpow_zero (ha := h1_nn) (1 : H₂ →L[ℂ] H₂), sub_self, ContinuousLinearMap.zero_comp]
  · rw [hsemi_ZI, hsemi_IZ]
    intro h
    have him := congrArg Complex.im h
    norm_num at him

end CompiledSourceErrataCounterexamples

end Papers.arxiv_2512_00227
