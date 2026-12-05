module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
public import Papers.arxiv_2510_04197.DiscreteQuasiEq
public import Papers.arxiv_2510_04197.GradHermite
public import Papers.arxiv_2510_04197.Model

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gauss--Hermite Velocity Sets, Precision Requirements, and Direct Parametrization

Formalization of Sec. 2.3.3 (`_main.tex:791-815`) and Appendices E--G (`_main.tex:2653-2792`)
of `arXiv:2510.04197v2` under standard Lean axioms: 1D Gauss--Hermite nodes/weights (`n = 4, 5`),
D2Q16/D2Q25 lattices with `(7, 7)`/`(9, 9)` exactness, the Table 3 printed-weights
discrepancy, Appendix E precision requirements and Grad--Hermite moment reconstruction, and
Appendix F direct parametrization (`directParamGEq`) with Split II equivalence and Split I order
elevation.

## Source correspondence

- `_main.tex` (`arXiv:2510.04197v2`):
  - Sec. 2.3.3 (`\label{sec:Requirements}`, lines 791--815),
    App. E (`\label{appendix:requirements}`, lines 2653--2716):
    `requiredGradOrderF`, `requiredGradOrderG`, `minQuadNodes1D`, `quadPrecision_admissible_iff`.
  - App. F (`\label{appendix:directParamEq}`, lines 2720--2740): `directParamGEq`,
    `directParamGEq_internalNonTranslational_moments`, `splitI_order3_truncation_fails`,
    `hermite4_sq_quadrature_four_vs_five`.
  - App. G (`\label{appendix:latticespecs}`, lines 2742--2792; Table 2: 2748--2765,
    Table 3: 2767--2792): `d2q16Nodes`, `d2q16Weights`, `d2q25Nodes`, `d2q25Weights`,
    `d2q25Table3PrintedWeights`.

## Source notes

- Appendix G, Table 3 (`_main.tex:2767-2792`): printed D2Q25 weights give `8 / 15` at `i = 0`
  (missing `8 / 15` from `64 / 225`) and omit `/ 60` on every `(7 ± 2√10)` factor
  (`d2q25_table3_printed_weights_disproof`, `1 < ∑ i, d2q25Table3PrintedWeights i`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal Polynomial

namespace Papers.arxiv_2510_04197

/-! ### 1. Explicit 1D Gauss--Hermite nodes and weights (`n = 4` and `n = 5`) -/

private lemma hermiteℝ_succ_succ_eval (n : ℕ) (x : ℝ) :
    (TauCeti.hermiteℝ (n + 2)).eval x =
      x * (TauCeti.hermiteℝ (n + 1)).eval x - ((n : ℝ) + 1) * (TauCeti.hermiteℝ n).eval x := by
  rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_add_two, map_sub, map_mul, map_nsmul,
    Polynomial.aeval_X, nsmul_eq_mul, TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ]
  push_cast; ring

private lemma hermiteℝ_two_eval (x : ℝ) : (TauCeti.hermiteℝ 2).eval x = x ^ 2 - 1 := by
  rw [hermiteℝ_succ_succ_eval 0 x, zero_add]
  simp only [TauCeti.eval_hermiteℝ, Polynomial.hermite_zero, Polynomial.hermite_one, map_one,
    Polynomial.aeval_X]; ring

private lemma hermiteℝ_three_eval (x : ℝ) : (TauCeti.hermiteℝ 3).eval x = x ^ 3 - 3 * x := by
  rw [hermiteℝ_succ_succ_eval 1 x, hermiteℝ_two_eval]
  simp only [TauCeti.eval_hermiteℝ, Polynomial.hermite_one, Polynomial.aeval_X]; ring

private lemma hermiteℝ_four_eval (x : ℝ) :
    (TauCeti.hermiteℝ 4).eval x = x ^ 4 - 6 * x ^ 2 + 3 := by
  rw [hermiteℝ_succ_succ_eval 2 x, hermiteℝ_three_eval, hermiteℝ_two_eval]; ring

private lemma hermiteℝ_five_eval (x : ℝ) :
    (TauCeti.hermiteℝ 5).eval x = x ^ 5 - 10 * x ^ 3 + 15 * x := by
  rw [hermiteℝ_succ_succ_eval 3 x, hermiteℝ_four_eval, hermiteℝ_three_eval]; ring

private lemma root_four_of_sq {x ε : ℝ} (hε : ε ^ 2 = 1) (hx : x ^ 2 = 3 + ε * Real.sqrt 6) :
    x ^ 4 - 6 * x ^ 2 + 3 = 0 := by
  calc x ^ 4 - 6 * x ^ 2 + 3 = (x ^ 2 - 3) ^ 2 - 6 := by ring
    _ = ε ^ 2 * Real.sqrt 6 ^ 2 - 6 := by rw [hx]; ring
    _ = 0 := by rw [hε, Real.sq_sqrt (by norm_num)]; ring

private lemma root_five_of_sq {x ε : ℝ} (hε : ε ^ 2 = 1) (hx : x ^ 2 = 5 + ε * Real.sqrt 10) :
    x ^ 5 - 10 * x ^ 3 + 15 * x = 0 := by
  calc x ^ 5 - 10 * x ^ 3 + 15 * x = x * ((x ^ 2 - 5) ^ 2 - 10) := by ring
    _ = x * (ε ^ 2 * Real.sqrt 10 ^ 2 - 10) := by rw [hx]; ring
    _ = 0 := by rw [hε, Real.sq_sqrt (by norm_num)]; ring

/-- Explicit nodes of the 4-point 1D Gauss--Hermite rule (`He_4(x) = x⁴ - 6x² + 3 = 0`). -/
theorem gaussHermiteNodes_four :
    Quadrature.gaussHermiteNodes 4 =
      ![-Real.sqrt (3 + Real.sqrt 6), -Real.sqrt (3 - Real.sqrt 6),
        Real.sqrt (3 - Real.sqrt 6), Real.sqrt (3 + Real.sqrt 6)] := by
  have hsq6 : Real.sqrt 6 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3m : 0 < 3 - Real.sqrt 6 := sub_pos.mpr hsq6
  have h3p : 0 < 3 + Real.sqrt 6 := by linarith [Real.sqrt_nonneg 6]
  refine (Quadrature.eq_gaussHermiteNodes_of_strictMono_roots (fun i j hij ↦ by
      have ha : 0 < Real.sqrt (3 - Real.sqrt 6) := Real.sqrt_pos.mpr h3m
      have hab : Real.sqrt (3 - Real.sqrt 6) < Real.sqrt (3 + Real.sqrt 6) :=
        Real.sqrt_lt_sqrt h3m.le (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)])
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith) fun i ↦ ?_).symm
  fin_cases i <;> dsimp <;> rw [hermiteℝ_four_eval]
  · exact root_four_of_sq (ε := 1) (by norm_num) (by rw [neg_sq, Real.sq_sqrt h3p.le]; ring)
  · exact root_four_of_sq (ε := -1) (by norm_num) (by rw [neg_sq, Real.sq_sqrt h3m.le]; ring)
  · exact root_four_of_sq (ε := -1) (by norm_num) (by rw [Real.sq_sqrt h3m.le]; ring)
  · exact root_four_of_sq (ε := 1) (by norm_num) (by rw [Real.sq_sqrt h3p.le]; ring)

private lemma gh4_weight_helper {x ε : ℝ} (hε : ε ^ 2 = 1) (hx : x ^ 2 = 3 + ε * Real.sqrt 6) :
    (Nat.factorial 3 : ℝ) / (4 * ((TauCeti.hermiteℝ 3).eval x) ^ 2) =
      (3 - ε * Real.sqrt 6) / 12 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3m : 0 < 3 - Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, hsq6]
  have hpos : 0 < 3 + ε * Real.sqrt 6 := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 6, h3m]
  have hden : 4 * (x ^ 3 - 3 * x) ^ 2 = 24 * (3 + ε * Real.sqrt 6) := by
    calc 4 * (x ^ 3 - 3 * x) ^ 2 = 4 * x ^ 2 * (x ^ 2 - 3) ^ 2 := by ring
      _ = 24 * (3 + ε * Real.sqrt 6) +
          4 * (3 + ε * Real.sqrt 6) * (ε ^ 2 * Real.sqrt 6 ^ 2 - 6) := by rw [hx]; ring
      _ = 24 * (3 + ε * Real.sqrt 6) := by rw [hε, hsq6]; ring
  rw [hermiteℝ_three_eval, hden, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial],
    div_eq_div_iff (by positivity) (by norm_num)]
  calc (6 : ℝ) * 12 = (3 - ε * Real.sqrt 6) * (24 * (3 + ε * Real.sqrt 6)) +
      24 * (ε ^ 2 * Real.sqrt 6 ^ 2 - 6) := by ring
    _ = (3 - ε * Real.sqrt 6) * (24 * (3 + ε * Real.sqrt 6)) := by rw [hε, hsq6]; ring

/-- Explicit weights of the 4-point 1D Gauss--Hermite rule. -/
theorem gaussHermiteWeight_four :
    Quadrature.gaussHermiteWeight 4 =
      ![(3 - Real.sqrt 6) / 12, (3 + Real.sqrt 6) / 12,
        (3 + Real.sqrt 6) / 12, (3 - Real.sqrt 6) / 12] := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3m : 0 ≤ 3 - Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, hsq6]
  have h3p : 0 ≤ 3 + Real.sqrt 6 := by linarith [Real.sqrt_nonneg 6]
  ext i; rw [gaussHermiteWeight_eq_factorial_div (by decide : 1 ≤ 4) i,
    show (4 - 1 : ℕ) = 3 from rfl, gaussHermiteNodes_four]
  fin_cases i <;> dsimp
  · exact (gh4_weight_helper (ε := 1) (by norm_num)
      (by rw [neg_sq, Real.sq_sqrt h3p]; ring)).trans (by ring)
  · exact (gh4_weight_helper (ε := -1) (by norm_num)
      (by rw [neg_sq, Real.sq_sqrt h3m]; ring)).trans (by ring)
  · exact (gh4_weight_helper (ε := -1) (by norm_num)
      (by rw [Real.sq_sqrt h3m]; ring)).trans (by ring)
  · exact (gh4_weight_helper (ε := 1) (by norm_num)
      (by rw [Real.sq_sqrt h3p]; ring)).trans (by ring)

/-- Explicit nodes of the 5-point 1D Gauss--Hermite rule (`He_5(x) = x⁵ - 10x³ + 15x = 0`). -/
theorem gaussHermiteNodes_five :
    Quadrature.gaussHermiteNodes 5 =
      ![-Real.sqrt (5 + Real.sqrt 10), -Real.sqrt (5 - Real.sqrt 10), 0,
        Real.sqrt (5 - Real.sqrt 10), Real.sqrt (5 + Real.sqrt 10)] := by
  have hsq10 : Real.sqrt 10 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5m : 0 < 5 - Real.sqrt 10 := sub_pos.mpr hsq10
  have h5p : 0 < 5 + Real.sqrt 10 := by linarith [Real.sqrt_nonneg 10]
  refine (Quadrature.eq_gaussHermiteNodes_of_strictMono_roots (fun i j hij ↦ by
      have ha : 0 < Real.sqrt (5 - Real.sqrt 10) := Real.sqrt_pos.mpr h5m
      have hab : Real.sqrt (5 - Real.sqrt 10) < Real.sqrt (5 + Real.sqrt 10) :=
        Real.sqrt_lt_sqrt h5m.le (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)])
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith) fun i ↦ ?_).symm
  fin_cases i <;> dsimp <;> rw [hermiteℝ_five_eval]
  · exact root_five_of_sq (ε := 1) (by norm_num) (by rw [neg_sq, Real.sq_sqrt h5p.le]; ring)
  · exact root_five_of_sq (ε := -1) (by norm_num) (by rw [neg_sq, Real.sq_sqrt h5m.le]; ring)
  · norm_num
  · exact root_five_of_sq (ε := -1) (by norm_num) (by rw [Real.sq_sqrt h5m.le]; ring)
  · exact root_five_of_sq (ε := 1) (by norm_num) (by rw [Real.sq_sqrt h5p.le]; ring)

private lemma gh5_weight_helper {x ε : ℝ} (hε : ε ^ 2 = 1) (hx : x ^ 2 = 5 + ε * Real.sqrt 10) :
    (Nat.factorial 4 : ℝ) / (5 * ((TauCeti.hermiteℝ 4).eval x) ^ 2) =
      (7 - 2 * ε * Real.sqrt 10) / 60 := by
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h7m : 0 < 7 - 2 * Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg 10, hsq10]
  have hpos : 0 < 7 + 2 * ε * Real.sqrt 10 := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 10, h7m]
  have hpoly : x ^ 4 - 6 * x ^ 2 + 3 = 8 + 4 * ε * Real.sqrt 10 := by
    calc x ^ 4 - 6 * x ^ 2 + 3 = (x ^ 2) ^ 2 - 6 * x ^ 2 + 3 := by ring
      _ = (5 + ε * Real.sqrt 10) ^ 2 - 6 * (5 + ε * Real.sqrt 10) + 3 := by rw [hx]
      _ = 8 + 4 * ε * Real.sqrt 10 + (ε ^ 2 * Real.sqrt 10 ^ 2 - 10) := by ring
      _ = 8 + 4 * ε * Real.sqrt 10 := by rw [hε, hsq10]; ring
  have hden : 5 * (x ^ 4 - 6 * x ^ 2 + 3) ^ 2 = 160 * (7 + 2 * ε * Real.sqrt 10) := by
    calc 5 * (x ^ 4 - 6 * x ^ 2 + 3) ^ 2 = 5 * (8 + 4 * ε * Real.sqrt 10) ^ 2 := by rw [hpoly]
      _ = 160 * (7 + 2 * ε * Real.sqrt 10) + 80 * (ε ^ 2 * Real.sqrt 10 ^ 2 - 10) := by ring
      _ = 160 * (7 + 2 * ε * Real.sqrt 10) := by rw [hε, hsq10]; ring
  rw [hermiteℝ_four_eval, hden, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial],
    div_eq_div_iff (by positivity) (by norm_num)]
  calc (24 : ℝ) * 60 = (7 - 2 * ε * Real.sqrt 10) * (160 * (7 + 2 * ε * Real.sqrt 10)) +
      640 * (ε ^ 2 * Real.sqrt 10 ^ 2 - 10) := by ring
    _ = (7 - 2 * ε * Real.sqrt 10) * (160 * (7 + 2 * ε * Real.sqrt 10)) := by rw [hε, hsq10]; ring

/-- Explicit weights of the 5-point 1D Gauss--Hermite rule. -/
theorem gaussHermiteWeight_five :
    Quadrature.gaussHermiteWeight 5 =
      ![(7 - 2 * Real.sqrt 10) / 60, (7 + 2 * Real.sqrt 10) / 60, 8 / 15,
        (7 + 2 * Real.sqrt 10) / 60, (7 - 2 * Real.sqrt 10) / 60] := by
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h5m : 0 ≤ 5 - Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg 10, hsq10]
  have h5p : 0 ≤ 5 + Real.sqrt 10 := by linarith [Real.sqrt_nonneg 10]
  ext i; rw [gaussHermiteWeight_eq_factorial_div (by decide : 1 ≤ 5) i,
    show (5 - 1 : ℕ) = 4 from rfl, gaussHermiteNodes_five]
  fin_cases i <;> dsimp
  · exact (gh5_weight_helper (ε := 1) (by norm_num)
      (by rw [neg_sq, Real.sq_sqrt h5p]; ring)).trans (by ring)
  · exact (gh5_weight_helper (ε := -1) (by norm_num)
      (by rw [neg_sq, Real.sq_sqrt h5m]; ring)).trans (by ring)
  · rw [hermiteℝ_four_eval]; norm_num [Nat.factorial]
  · exact (gh5_weight_helper (ε := -1) (by norm_num)
      (by rw [Real.sq_sqrt h5m]; ring)).trans (by ring)
  · exact (gh5_weight_helper (ε := 1) (by norm_num)
      (by rw [Real.sq_sqrt h5p]; ring)).trans (by ring)

/-! ### 2. Appendix G: D2Q16, D2Q25, and the Table 3 printed-weights discrepancy -/

private def finTwoDepEquiv (Q : ℕ) : Fin Q × Fin Q ≃ ((k : Fin 2) → Fin (![Q, Q] k)) where
  toFun p k := match k with | 0 => p.1 | 1 => p.2
  invFun idx := (idx 0, idx 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv idx := by funext k; fin_cases k <;> rfl

private lemma sum_eq_tensorGaussHermiteEval_two {Q n : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (eQ : Fin n ≃ Fin Q × Fin Q)
    {w : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ i, w i = Quadrature.gaussHermiteWeight Q (eQ i).1 *
      Quadrature.gaussHermiteWeight Q (eQ i).2)
    (hv : ∀ i, v i = !₂[Quadrature.gaussHermiteNodes Q (eQ i).1,
      Quadrature.gaussHermiteNodes Q (eQ i).2])
    (F : EuclideanSpace ℝ (Fin 2) → E) :
    ∑ i : Fin n, w i • F (v i) =
      Quadrature.tensorGaussHermiteEval ![Q, Q] (fun y ↦ F (WithLp.toLp 2 y)) := by
  let e : Fin n ≃ ((k : Fin 2) → Fin (![Q, Q] k)) := eQ.trans (finTwoDepEquiv Q)
  rw [Quadrature.tensorGaussHermiteEval_apply, ← Fintype.sum_equiv e]
  intro i; rw [hw i, hv i]
  have hprod : (∏ k : Fin 2, Quadrature.gaussHermiteWeight (![Q, Q] k) (e i k)) =
      Quadrature.gaussHermiteWeight Q (eQ i).1 * Quadrature.gaussHermiteWeight Q (eQ i).2 := by
    rw [Fin.prod_univ_two]; rfl
  have hnode : (fun k : Fin 2 ↦ Quadrature.gaussHermiteNodes (![Q, Q] k) (e i k)) =
      ![Quadrature.gaussHermiteNodes Q (eQ i).1, Quadrature.gaussHermiteNodes Q (eQ i).2] := by
    funext k; fin_cases k <;> rfl
  rw [hprod, hnode]

private lemma integrable_mvPoly_pi {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  rw [show (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P) =
      fun y ↦ ∑ e ∈ P.support, P.coeff e * ∏ c : Fin d, y c ^ e c from
    funext fun y ↦ MvPolynomial.eval_eq' y P]
  exact integrable_finsetSum _ fun e _ ↦
    (Integrable.fintype_prod fun c ↦ TauCeti.integrable_pow_gaussianReal 0 1 (e c)).const_mul _

private lemma fEq_eq_mul_prod_gaussianPDFReal {d : ℕ} (ρ : ℝ) (vθ : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin d)) :
    fEq d ρ 0 1 vθ v = ρ * ∏ c : Fin d, gaussianPDFReal 0 vθ (v c) := by
  have hpi : 0 ≤ 2 * Real.pi * vθ := by positivity
  have hpow : ((Real.sqrt (2 * Real.pi * vθ))⁻¹) ^ d =
      ((2 * Real.pi * vθ) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi]; congr 2; ring
  have hsum : (∑ c : Fin d, -(v c) ^ 2 / (2 * vθ)) = -‖v‖ ^ 2 / (2 * vθ) := by
    rw [EuclideanSpace.real_norm_sq_eq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [fEq_apply, KineticTransport.maxwellian_apply, one_mul, sub_zero, div_eq_mul_inv]
  simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hpow, hsum]; ring

private lemma integrable_prod_pow_fEq {d : ℕ} (ρ : ℝ) {vθ : ℝ≥0} (hvθ : vθ ≠ 0)
    (e : Fin d → ℕ) :
    Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (∏ c : Fin d, v c ^ e c) * fEq d ρ 0 1 vθ v) := by
  have h0 : Integrable
      (fun y : Fin d → ℝ ↦ ∏ c : Fin d, y c ^ e c * gaussianPDFReal 0 vθ (y c)) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (f := fun c x ↦ x ^ e c * gaussianPDFReal 0 vθ x) fun c ↦
      ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hvθ).mp
        (TauCeti.integrable_pow_gaussianReal 0 vθ (e c))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [smul_eq_mul, mul_comm])
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ (∏ c : Fin d, v c ^ e c) * fEq d ρ 0 1 vθ v) =
      fun v ↦ ρ * ∏ c : Fin d, v c ^ e c * gaussianPDFReal 0 vθ (v c) from by
    ext v; rw [fEq_eq_mul_prod_gaussianPDFReal ρ vθ v, mul_left_comm, ← Finset.prod_mul_distrib]]
  exact (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr h0).const_mul ρ

private lemma integral_fEq_prod_pow {d : ℕ} (ρ : ℝ) {vθ : ℝ≥0} (hvθ : vθ ≠ 0) (e : Fin d → ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d), (∏ c : Fin d, v c ^ e c) * fEq d ρ 0 1 vθ v) =
      ρ * ∏ c : Fin d, ∫ x : ℝ, x ^ e c ∂(gaussianReal 0 vθ) := by
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ (∏ c : Fin d, v c ^ e c) * fEq d ρ 0 1 vθ v) =
      fun v ↦ ρ * ∏ c : Fin d, (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v c ^ e c *
        gaussianPDFReal 0 vθ ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v c) from by
      ext v; rw [fEq_eq_mul_prod_gaussianPDFReal ρ vθ v, mul_left_comm, ← Finset.prod_mul_distrib]
      rfl, integral_const_mul,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
      (fun y : Fin d → ℝ ↦ ∏ c : Fin d, y c ^ e c * gaussianPDFReal 0 vθ (y c)),
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun c (x : ℝ) ↦ x ^ e c * gaussianPDFReal 0 vθ x)]
  refine congrArg (ρ * ·) (Finset.prod_congr rfl fun c _ ↦ ?_)
  rw [integral_gaussianReal_eq_integral_smul hvθ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Bridge between Gaussian `Measure.pi` expectation and `gaussWeight` integral for
polynomials. -/
theorem integral_pi_gaussianReal_eq_integral_gaussWeight {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    (∫ y : Fin d → ℝ, MvPolynomial.eval y p
        ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1))) =
      ∫ v : EuclideanSpace ℝ (Fin d), MvPolynomial.eval v.ofLp p * gaussWeight v := by
  have hgw : ∀ v : EuclideanSpace ℝ (Fin d), gaussWeight v = fEq d 1 0 1 ((1 : ℝ≥0) : ℝ) v :=
    fun v ↦ by rw [gaussWeight_eq_maxwellian, fEq_apply, NNReal.coe_one, one_mul]
  rw [show (fun y : Fin d → ℝ ↦ MvPolynomial.eval y p) =
      fun y ↦ ∑ e ∈ p.support, p.coeff e * ∏ c : Fin d, y c ^ e c from
      funext fun y ↦ MvPolynomial.eval_eq' y p,
    show (fun v : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval v.ofLp p * gaussWeight v) =
      fun v ↦ ∑ e ∈ p.support, p.coeff e * ((∏ c : Fin d, v c ^ e c) * gaussWeight v) from by
      ext v; rw [MvPolynomial.eval_eq', Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ ↦ by ring,
    integral_finsetSum _ fun e _ ↦ (Integrable.fintype_prod fun c ↦
      TauCeti.integrable_pow_gaussianReal 0 1 (e c)).const_mul _,
    integral_finsetSum _ fun e _ ↦ by
      simp_rw [hgw]; exact (integrable_prod_pow_fEq 1 one_ne_zero e).const_mul _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    integral_fintype_prod_eq_prod (f := fun c (x : ℝ) ↦ x ^ e c)]
  simp_rw [hgw]; rw [integral_fEq_prod_pow 1 one_ne_zero e, one_mul]

/-- Discrete velocity set of the D2Q16 lattice (`Table 2`, `_main.tex:2748-2765`, `T_ref = 1`). -/
def d2q16Nodes : Fin 16 → EuclideanSpace ℝ (Fin 2) :=
  let a := Real.sqrt (3 - Real.sqrt 6); let b := Real.sqrt (3 + Real.sqrt 6)
  ![!₂[a, a], !₂[-a, a], !₂[-a, -a], !₂[a, -a], !₂[a, b], !₂[-a, b], !₂[-a, -b], !₂[a, -b],
    !₂[b, a], !₂[-b, a], !₂[-b, -a], !₂[b, -a], !₂[b, b], !₂[-b, b], !₂[-b, -b], !₂[b, -b]]

theorem d2q16Nodes_def :
    d2q16Nodes = let a := Real.sqrt (3 - Real.sqrt 6); let b := Real.sqrt (3 + Real.sqrt 6)
      ![!₂[a, a], !₂[-a, a], !₂[-a, -a], !₂[a, -a], !₂[a, b], !₂[-a, b], !₂[-a, -b], !₂[a, -b],
        !₂[b, a], !₂[-b, a], !₂[-b, -a], !₂[b, -a], !₂[b, b], !₂[-b, b], !₂[-b, -b], !₂[b, -b]] :=
  d2q16Nodes.eq_1

/-- Quadrature weights of the D2Q16 lattice (`Table 2`, `_main.tex:2748-2765`). -/
def d2q16Weights : Fin 16 → ℝ :=
  let wp := (3 + Real.sqrt 6) / 12; let wm := (3 - Real.sqrt 6) / 12
  ![wp * wp, wp * wp, wp * wp, wp * wp, wp * wm, wp * wm, wp * wm, wp * wm,
    wm * wp, wm * wp, wm * wp, wm * wp, wm * wm, wm * wm, wm * wm, wm * wm]

theorem d2q16Weights_def :
    d2q16Weights = let wp := (3 + Real.sqrt 6) / 12; let wm := (3 - Real.sqrt 6) / 12
      ![wp * wp, wp * wp, wp * wp, wp * wp, wp * wm, wp * wm, wp * wm, wp * wm,
        wm * wp, wm * wp, wm * wp, wm * wp, wm * wm, wm * wm, wm * wm, wm * wm] :=
  d2q16Weights.eq_1

/-- Tensor-product equivalence `Fin 16 ≃ Fin 4 × Fin 4` for D2Q16. -/
def d2q16Equiv : Fin 16 ≃ Fin 4 × Fin 4 where
  toFun := ![(2, 2), (1, 2), (1, 1), (2, 1), (2, 3), (1, 3), (1, 0), (2, 0),
             (3, 2), (0, 2), (0, 1), (3, 1), (3, 3), (0, 3), (0, 0), (3, 0)]
  invFun p := ![![14, 10, 9, 13], ![6, 2, 1, 5], ![7, 3, 0, 4], ![15, 11, 8, 12]] p.1 p.2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

theorem d2q16Nodes_eq_gaussHermite (i : Fin 16) :
    d2q16Nodes i = !₂[Quadrature.gaussHermiteNodes 4 (d2q16Equiv i).1,
      Quadrature.gaussHermiteNodes 4 (d2q16Equiv i).2] := by
  rw [d2q16Nodes_def, gaussHermiteNodes_four]; fin_cases i <;> rfl

theorem d2q16Weights_eq_gaussHermite (i : Fin 16) :
    d2q16Weights i = Quadrature.gaussHermiteWeight 4 (d2q16Equiv i).1 *
      Quadrature.gaussHermiteWeight 4 (d2q16Equiv i).2 := by
  rw [d2q16Weights_def, gaussHermiteWeight_four]; fin_cases i <;> rfl

theorem d2q16Weights_pos (i : Fin 16) : 0 < d2q16Weights i := by
  rw [d2q16Weights_eq_gaussHermite]
  exact mul_pos (Quadrature.gaussHermiteWeight_pos _) (Quadrature.gaussHermiteWeight_pos _)

theorem d2q16_sum_eq_tensorGaussHermiteEval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : EuclideanSpace ℝ (Fin 2) → E) :
    ∑ i : Fin 16, d2q16Weights i • F (d2q16Nodes i) =
      Quadrature.tensorGaussHermiteEval ![4, 4] (fun y ↦ F (WithLp.toLp 2 y)) :=
  sum_eq_tensorGaussHermiteEval_two d2q16Equiv d2q16Weights_eq_gaussHermite
    d2q16Nodes_eq_gaussHermite F

theorem d2q16Weights_sum_eq_one : ∑ i : Fin 16, d2q16Weights i = 1 := by
  simpa only [smul_eq_mul, mul_one] using
    (d2q16_sum_eq_tensorGaussHermiteEval (fun _ ↦ (1 : ℝ))).trans
      (Quadrature.tensorGaussHermiteEval_const (N := ![4, 4])
        (fun k ↦ by fin_cases k <;> decide) (1 : ℝ))

/-- Exactness of D2Q16 for bivariate polynomials of coordinate degree at most `(7, 7)`. -/
theorem d2q16_mvPolynomial_exact {p : MvPolynomial (Fin 2) ℝ}
    (hp0 : p.degreeOf 0 ≤ 7) (hp1 : p.degreeOf 1 ≤ 7) :
    ∑ i : Fin 16, d2q16Weights i * MvPolynomial.eval (d2q16Nodes i).ofLp p =
      ∫ y : Fin 2 → ℝ, MvPolynomial.eval y p
        ∂(Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)) := by
  simpa only [smul_eq_mul, WithLp.ofLp_toLp] using
    (d2q16_sum_eq_tensorGaussHermiteEval (fun v ↦ MvPolynomial.eval v.ofLp p)).trans
      (Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le (N := ![4, 4])
        (fun k ↦ by fin_cases k <;> decide)
        (fun k ↦ by fin_cases k <;> [exact hp0; exact hp1]))

theorem d2q16_mvPolynomial_exact_gaussWeight {p : MvPolynomial (Fin 2) ℝ}
    (hp0 : p.degreeOf 0 ≤ 7) (hp1 : p.degreeOf 1 ≤ 7) :
    ∑ i : Fin 16, d2q16Weights i * MvPolynomial.eval (d2q16Nodes i).ofLp p =
      ∫ v : EuclideanSpace ℝ (Fin 2), MvPolynomial.eval v.ofLp p * gaussWeight v :=
  (d2q16_mvPolynomial_exact hp0 hp1).trans (integral_pi_gaussianReal_eq_integral_gaussWeight p)

/-- Discrete velocity set of D2Q25 (`Table 3`, `_main.tex:2767-2792`, `0..24`, `T_ref = 1`). -/
def d2q25Nodes : Fin 25 → EuclideanSpace ℝ (Fin 2) :=
  let a := Real.sqrt (5 - Real.sqrt 10); let b := Real.sqrt (5 + Real.sqrt 10)
  ![!₂[0, 0], !₂[a, 0], !₂[0, a], !₂[-a, 0], !₂[0, -a], !₂[a, a], !₂[-a, a], !₂[-a, -a],
    !₂[a, -a], !₂[b, 0], !₂[0, b], !₂[-b, 0], !₂[0, -b], !₂[b, a], !₂[a, b], !₂[-a, b],
    !₂[-b, a], !₂[-b, -a], !₂[-a, -b], !₂[a, -b], !₂[b, -a], !₂[b, b], !₂[-b, b], !₂[-b, -b],
    !₂[b, -b]]

theorem d2q25Nodes_def :
    d2q25Nodes = let a := Real.sqrt (5 - Real.sqrt 10); let b := Real.sqrt (5 + Real.sqrt 10)
      ![!₂[0, 0], !₂[a, 0], !₂[0, a], !₂[-a, 0], !₂[0, -a], !₂[a, a], !₂[-a, a], !₂[-a, -a],
        !₂[a, -a], !₂[b, 0], !₂[0, b], !₂[-b, 0], !₂[0, -b], !₂[b, a], !₂[a, b], !₂[-a, b],
        !₂[-b, a], !₂[-b, -a], !₂[-a, -b], !₂[a, -b], !₂[b, -a], !₂[b, b], !₂[-b, b], !₂[-b, -b],
        !₂[b, -b]] :=
  d2q25Nodes.eq_1

/-- Exact normalized D2Q25 quadrature weights following Table 3 row indexing `0..24`. -/
def d2q25Weights : Fin 25 → ℝ :=
  let w0 : ℝ := 8 / 15; let wp := (7 + 2 * Real.sqrt 10) / 60
  let wm := (7 - 2 * Real.sqrt 10) / 60
  ![w0 * w0, wp * w0, w0 * wp, wp * w0, w0 * wp, wp * wp, wp * wp, wp * wp, wp * wp, wm * w0,
    w0 * wm, wm * w0, w0 * wm, wm * wp, wp * wm, wp * wm, wm * wp, wm * wp, wp * wm, wp * wm,
    wm * wp, wm * wm, wm * wm, wm * wm, wm * wm]

theorem d2q25Weights_def :
    d2q25Weights = let w0 : ℝ := 8 / 15; let wp := (7 + 2 * Real.sqrt 10) / 60
      let wm := (7 - 2 * Real.sqrt 10) / 60
      ![w0 * w0, wp * w0, w0 * wp, wp * w0, w0 * wp, wp * wp, wp * wp, wp * wp, wp * wp, wm * w0,
        w0 * wm, wm * w0, w0 * wm, wm * wp, wp * wm, wp * wm, wm * wp, wm * wp, wp * wm, wp * wm,
        wm * wp, wm * wm, wm * wm, wm * wm, wm * wm] :=
  d2q25Weights.eq_1

/-- Tensor-product equivalence `Fin 25 ≃ Fin 5 × Fin 5` matching Table 3 row indices `0..24`. -/
def d2q25Equiv : Fin 25 ≃ Fin 5 × Fin 5 where
  toFun := ![(2, 2), (3, 2), (2, 3), (1, 2), (2, 1), (3, 3), (1, 3), (1, 1), (3, 1),
             (4, 2), (2, 4), (0, 2), (2, 0), (4, 3), (3, 4), (1, 4), (0, 3),
             (0, 1), (1, 0), (3, 0), (4, 1), (4, 4), (0, 4), (0, 0), (4, 0)]
  invFun p := ![![23, 17, 11, 16, 22], ![18, 7, 3, 6, 15], ![12, 4, 0, 2, 10],
                ![19, 8, 1, 5, 14], ![24, 20, 9, 13, 21]] p.1 p.2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

theorem d2q25Nodes_eq_gaussHermite (i : Fin 25) :
    d2q25Nodes i = !₂[Quadrature.gaussHermiteNodes 5 (d2q25Equiv i).1,
      Quadrature.gaussHermiteNodes 5 (d2q25Equiv i).2] := by
  rw [d2q25Nodes_def, gaussHermiteNodes_five]; fin_cases i <;> rfl

theorem d2q25Weights_eq_gaussHermite (i : Fin 25) :
    d2q25Weights i = Quadrature.gaussHermiteWeight 5 (d2q25Equiv i).1 *
      Quadrature.gaussHermiteWeight 5 (d2q25Equiv i).2 := by
  rw [d2q25Weights_def, gaussHermiteWeight_five]; fin_cases i <;> rfl

theorem d2q25Weights_pos (i : Fin 25) : 0 < d2q25Weights i := by
  rw [d2q25Weights_eq_gaussHermite]
  exact mul_pos (Quadrature.gaussHermiteWeight_pos _) (Quadrature.gaussHermiteWeight_pos _)

theorem d2q25_sum_eq_tensorGaussHermiteEval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : EuclideanSpace ℝ (Fin 2) → E) :
    ∑ i : Fin 25, d2q25Weights i • F (d2q25Nodes i) =
      Quadrature.tensorGaussHermiteEval ![5, 5] (fun y ↦ F (WithLp.toLp 2 y)) :=
  sum_eq_tensorGaussHermiteEval_two d2q25Equiv d2q25Weights_eq_gaussHermite
    d2q25Nodes_eq_gaussHermite F

theorem d2q25Weights_sum_eq_one : ∑ i : Fin 25, d2q25Weights i = 1 := by
  simpa only [smul_eq_mul, mul_one] using
    (d2q25_sum_eq_tensorGaussHermiteEval (fun _ ↦ (1 : ℝ))).trans
      (Quadrature.tensorGaussHermiteEval_const (N := ![5, 5])
        (fun k ↦ by fin_cases k <;> decide) (1 : ℝ))

/-- Exactness of D2Q25 for bivariate polynomials of coordinate degree at most `(9, 9)`. -/
theorem d2q25_mvPolynomial_exact {p : MvPolynomial (Fin 2) ℝ}
    (hp0 : p.degreeOf 0 ≤ 9) (hp1 : p.degreeOf 1 ≤ 9) :
    ∑ i : Fin 25, d2q25Weights i * MvPolynomial.eval (d2q25Nodes i).ofLp p =
      ∫ y : Fin 2 → ℝ, MvPolynomial.eval y p
        ∂(Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)) := by
  simpa only [smul_eq_mul, WithLp.ofLp_toLp] using
    (d2q25_sum_eq_tensorGaussHermiteEval (fun v ↦ MvPolynomial.eval v.ofLp p)).trans
      (Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le (N := ![5, 5])
        (fun k ↦ by fin_cases k <;> decide)
        (fun k ↦ by fin_cases k <;> [exact hp0; exact hp1]))

theorem d2q25_mvPolynomial_exact_gaussWeight {p : MvPolynomial (Fin 2) ℝ}
    (hp0 : p.degreeOf 0 ≤ 9) (hp1 : p.degreeOf 1 ≤ 9) :
    ∑ i : Fin 25, d2q25Weights i * MvPolynomial.eval (d2q25Nodes i).ofLp p =
      ∫ v : EuclideanSpace ℝ (Fin 2), MvPolynomial.eval v.ofLp p * gaussWeight v :=
  (d2q25_mvPolynomial_exact hp0 hp1).trans (integral_pi_gaussianReal_eq_integral_gaussWeight p)

/-- Literally transcribed D2Q25 weights printed in Table 3 (`_main.tex:2767-2792`). -/
def d2q25Table3PrintedWeights : Fin 25 → ℝ :=
  let w0 : ℝ := 8 / 15; let pp := 7 + 2 * Real.sqrt 10; let pm := 7 - 2 * Real.sqrt 10
  ![w0, w0 * pp, pp * w0, w0 * pp, pp * w0, pp * pp, pp * pp, pp * pp, pp * pp,
    pm * w0, w0 * pm, pm * w0, w0 * pm, pm * pp, pp * pm, pp * pm, pm * pp,
    pm * pp, pp * pm, pp * pm, pm * pp, pm * pm, pm * pm, pm * pm, pm * pm]

theorem d2q25Table3PrintedWeights_def :
    d2q25Table3PrintedWeights =
      let w0 : ℝ := 8 / 15; let pp := 7 + 2 * Real.sqrt 10; let pm := 7 - 2 * Real.sqrt 10
      ![w0, w0 * pp, pp * w0, w0 * pp, pp * w0, pp * pp, pp * pp, pp * pp, pp * pp,
        pm * w0, w0 * pm, pm * w0, w0 * pm, pm * pp, pp * pm, pp * pm, pm * pp,
        pm * pp, pp * pm, pp * pm, pm * pp, pm * pm, pm * pm, pm * pm, pm * pm] :=
  d2q25Table3PrintedWeights.eq_1

/-- **Source-discrepancy disproof on Table 3 (`_main.tex:2767-2792`)**: printed weights
disagree with `d2q25Weights` at `i = 0, 1` and sum strictly above `1`, violating zeroth-moment
conservation. -/
theorem d2q25_table3_printed_weights_disproof :
    d2q25Table3PrintedWeights 0 ≠ d2q25Weights 0 ∧
    d2q25Table3PrintedWeights 1 ≠ d2q25Weights 1 ∧
    1 < ∑ i : Fin 25, d2q25Table3PrintedWeights i ∧
    discM0 d2q25Table3PrintedWeights ≠ 1 := by
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hpm : 0 ≤ 7 - 2 * Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg 10, hsq10]
  have hpp : 0 ≤ 7 + 2 * Real.sqrt 10 := by linarith [Real.sqrt_nonneg 10]
  have hnonneg : ∀ i : Fin 25, 0 ≤ d2q25Table3PrintedWeights i := fun i ↦ by
    rw [d2q25Table3PrintedWeights_def]; fin_cases i <;> dsimp <;> positivity
  have hw1 : 1 < d2q25Table3PrintedWeights 1 := by
    rw [d2q25Table3PrintedWeights_def]; dsimp; nlinarith [Real.sqrt_nonneg 10]
  have hsum : 1 < ∑ i : Fin 25, d2q25Table3PrintedWeights i :=
    hw1.trans_le (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ (1 : Fin 25)))
  refine ⟨?_, ?_, hsum, by rw [discM0_def]; exact hsum.ne'⟩
  · rw [d2q25Table3PrintedWeights_def, d2q25Weights_def]; dsimp; norm_num
  · rw [d2q25Table3PrintedWeights_def, d2q25Weights_def]; dsimp; intro h; nlinarith

/-! ### 3. Appendix E: Moment precision requirements and Grad--Hermite quadrature exactness -/

/-- Minimum Grad--Hermite expansion order `N` required for `f` (`_main.tex:796, 2653-2716`). -/
def requiredGradOrderF (split : EnergySplit) (isNSF : Bool) : ℕ :=
  match split, isNSF with
  | .totalEnergy, true => 3
  | .internalNonTranslational, true => 4
  | .totalEnergy, false => 2
  | .internalNonTranslational, false => 3

@[simp, grind =] theorem requiredGradOrderF_totalEnergy_true :
    requiredGradOrderF .totalEnergy true = 3 := requiredGradOrderF.eq_1
@[simp, grind =] theorem requiredGradOrderF_internalNonTranslational_true :
    requiredGradOrderF .internalNonTranslational true = 4 := requiredGradOrderF.eq_2
@[simp, grind =] theorem requiredGradOrderF_totalEnergy_false :
    requiredGradOrderF .totalEnergy false = 2 := requiredGradOrderF.eq_3
@[simp, grind =] theorem requiredGradOrderF_internalNonTranslational_false :
    requiredGradOrderF .internalNonTranslational false = 3 := requiredGradOrderF.eq_4

theorem requiredGradOrderF_def (split : EnergySplit) (isNSF : Bool) :
    requiredGradOrderF split isNSF = match split, isNSF with
      | .totalEnergy, true => 3 | .internalNonTranslational, true => 4
      | .totalEnergy, false => 2 | .internalNonTranslational, false => 3 := by
  cases split <;> cases isNSF <;> simp

/-- Minimum Grad--Hermite expansion order required for `g` (`2` for NSF, `1` for Euler). -/
def requiredGradOrderG (isNSF : Bool) : ℕ := if isNSF then 2 else 1

theorem requiredGradOrderG_def (isNSF : Bool) :
    requiredGradOrderG isNSF = if isNSF then 2 else 1 := requiredGradOrderG.eq_1 isNSF
@[simp, grind =] theorem requiredGradOrderG_true : requiredGradOrderG true = 2 := by
  rw [requiredGradOrderG_def]; decide
@[simp, grind =] theorem requiredGradOrderG_false : requiredGradOrderG false = 1 := by
  rw [requiredGradOrderG_def]; decide

/-- Minimum 1D Gauss--Hermite nodes `Q` satisfying `2N ≤ 2Q - 1`. -/
def minQuadNodes1D (split : EnergySplit) (isNSF : Bool) : ℕ :=
  requiredGradOrderF split isNSF + 1

theorem minQuadNodes1D_def (split : EnergySplit) (isNSF : Bool) :
    minQuadNodes1D split isNSF = requiredGradOrderF split isNSF + 1 :=
  minQuadNodes1D.eq_1 split isNSF
@[simp, grind =] theorem minQuadNodes1D_apply (split : EnergySplit) (isNSF : Bool) :
    minQuadNodes1D split isNSF = requiredGradOrderF split isNSF + 1 :=
  minQuadNodes1D.eq_1 split isNSF

theorem quadPrecision_admissible_iff {N Q : ℕ} (hQ : 0 < Q) :
    2 * N ≤ 2 * Q - 1 ↔ N + 1 ≤ Q := by omega

theorem d2q16_admissible_splitI_nsf :
    minQuadNodes1D .totalEnergy true = 4 ∧
    2 * requiredGradOrderF .totalEnergy true ≤ 2 * 4 - 1 ∧
    2 * requiredGradOrderG true ≤ 2 * 4 - 1 := by simp

theorem d2q16_admissible_splitII_euler :
    minQuadNodes1D .internalNonTranslational false = 4 ∧
    2 * requiredGradOrderF .internalNonTranslational false ≤ 2 * 4 - 1 ∧
    2 * requiredGradOrderG false ≤ 2 * 4 - 1 := by simp

theorem d2q16_insufficient_splitII_nsf :
    ¬ (2 * requiredGradOrderF .internalNonTranslational true ≤ 2 * 4 - 1) ∧
    minQuadNodes1D .internalNonTranslational true = 5 := by simp

theorem d2q25_admissible_splitII_nsf :
    minQuadNodes1D .internalNonTranslational true = 5 ∧
    2 * requiredGradOrderF .internalNonTranslational true ≤ 2 * 5 - 1 ∧
    2 * requiredGradOrderG true ≤ 2 * 5 - 1 := by simp

theorem euler_order_one_less (split : EnergySplit) :
    requiredGradOrderF split false + 1 = requiredGradOrderF split true ∧
    requiredGradOrderG false + 1 = requiredGradOrderG true := by cases split <;> simp

private lemma gradHermite_poly_rep {d N : ℕ} (a : (n : ℕ) → (Fin n → Fin d) → ℝ) :
    ∃ G : MvPolynomial (Fin d) ℝ, (∀ c : Fin d, G.degreeOf c ≤ N) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        (∑ n ∈ Finset.range (N + 1), gradHermiteTerm a 1 n v) = MvPolynomial.eval v.ofLp G := by
  let G : MvPolynomial (Fin d) ℝ :=
    ∑ n ∈ Finset.range (N + 1), MvPolynomial.C (n.factorial : ℝ)⁻¹ *
      ∑ idx : Fin n → Fin d, MvPolynomial.C (a n idx) * hermitePolyTensor n idx 1
  refine ⟨G, fun c ↦ (MvPolynomial.degreeOf_sum_le c _ _).trans (Finset.sup_le fun n hn ↦ ?_),
    fun v ↦ ?_⟩
  · refine (MvPolynomial.degreeOf_mul_le c _ _).trans ?_; rw [MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_sum_le c _ _).trans (Finset.sup_le fun idx _ ↦ ?_)
    refine (MvPolynomial.degreeOf_mul_le c _ _).trans ?_; rw [MvPolynomial.degreeOf_C, zero_add]
    exact (hermitePolyTensor_degreeOf_le n idx 1 c).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  · simp only [G, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [gradHermiteTerm_apply, one_pow, mul_one]
    congr 1; exact Finset.sum_congr rfl fun idx _ ↦ by rw [hermiteTensor_apply]

private lemma integrable_poly_mul_gradHermite {d N : ℕ}
    (a : (n : ℕ) → (Fin n → Fin d) → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P *
        ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a 1 n (WithLp.toLp 2 y))
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) := by
  obtain ⟨G, -, hG⟩ := gradHermite_poly_rep a (N := N) (d := d)
  rw [show (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P *
        ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a 1 n (WithLp.toLp 2 y)) =
      fun y ↦ MvPolynomial.eval y (P * G) from
    funext fun y ↦ by rw [MvPolynomial.eval_mul, hG (WithLp.toLp 2 y)]]
  exact integrable_mvPoly_pi (P * G)

private lemma integral_hermitePolyTensor_mul_gradHermite_eq {d N k : ℕ}
    {M : (n : ℕ) → (Fin n → Fin d) → ℝ} (idx : Fin k → Fin d) :
    (∫ y : Fin d → ℝ, MvPolynomial.eval y (hermitePolyTensor k idx 1) *
        ∑ n ∈ Finset.range (N + 1),
          gradHermiteTerm (fun n i ↦ hermiteCoeffFromMoments M n i 1) 1 n (WithLp.toLp 2 y)
        ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1))) =
      if k ≤ N then hermiteCoeffFromMoments M k idx 1 else 0 := by
  let a := fun n i ↦ hermiteCoeffFromMoments M n i 1
  have hrew : ∀ (n : ℕ) (y : Fin d → ℝ),
      MvPolynomial.eval y (hermitePolyTensor k idx 1) * gradHermiteTerm a 1 n (WithLp.toLp 2 y) =
        ∑ idx' : Fin n → Fin d, ((n.factorial : ℝ)⁻¹ * a n idx') *
          MvPolynomial.eval y (hermitePolyTensor k idx 1 * hermitePolyTensor n idx' 1) :=
    fun n y ↦ by
      rw [gradHermiteTerm_apply, one_pow, mul_one, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx' _ ↦ by
        rw [hermiteTensor_apply, MvPolynomial.eval_mul]; ring
  have hint_n : ∀ n : ℕ, Integrable (fun y : Fin d → ℝ ↦
      MvPolynomial.eval y (hermitePolyTensor k idx 1) * gradHermiteTerm a 1 n (WithLp.toLp 2 y))
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) := fun n ↦ by
    simp_rw [hrew n]; exact integrable_finsetSum _ fun _ _ ↦ (integrable_mvPoly_pi _).const_mul _
  have hzero : ∀ {n : ℕ}, n ≠ k →
      (∫ y : Fin d → ℝ, MvPolynomial.eval y (hermitePolyTensor k idx 1) *
          gradHermiteTerm a 1 n (WithLp.toLp 2 y)
        ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1))) = 0 := fun {n} hnk ↦ by
    simp_rw [hrew n]; rw [integral_finsetSum _ fun _ _ ↦ (integrable_mvPoly_pi _).const_mul _]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      simp_rw [MvPolynomial.eval_mul]
      rw [integral_const_mul, hermitePolyTensor_integral_pi_ne hnk.symm, mul_zero]
  rw [show (fun y : Fin d → ℝ ↦ MvPolynomial.eval y (hermitePolyTensor k idx 1) *
        ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a 1 n (WithLp.toLp 2 y)) = fun y ↦
      ∑ n ∈ Finset.range (N + 1), MvPolynomial.eval y (hermitePolyTensor k idx 1) *
        gradHermiteTerm a 1 n (WithLp.toLp 2 y) from funext fun _ ↦ Finset.mul_sum _ _ _,
    integral_finsetSum _ fun n _ ↦ hint_n n]
  by_cases hk : k ≤ N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun _ _ hnk ↦ hzero hnk)
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hm)]
    simp_rw [hrew k]; rw [integral_finsetSum _ fun _ _ ↦ (integrable_mvPoly_pi _).const_mul _]
    simp_rw [MvPolynomial.eval_mul, integral_const_mul, hermitePolyTensor_integral_pi,
      Finset.mul_sum]
    have hperm : ∀ σ : Equiv.Perm (Fin k),
        (∑ idx' : Fin k → Fin d, ((k.factorial : ℝ)⁻¹ * a k idx') *
          ∏ j : Fin k, if idx j = idx' (σ j) then (1 : ℝ) else 0) =
        (k.factorial : ℝ)⁻¹ * a k idx := fun σ ↦ by
      rw [Finset.sum_eq_single (idx ∘ σ.symm)]
      · simp [a, hermiteCoeffFromMoments_perm M σ.symm idx 1]
      · intro idx' _ hne
        have : ∃ j : Fin k, idx j ≠ idx' (σ j) := by
          by_contra! hall; apply hne; funext m
          have h0 := hall (σ.symm m); simp only [Equiv.apply_symm_apply] at h0; exact h0.symm
        obtain ⟨j, hj⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun n hn ↦ hzero (by have := Finset.mem_range.mp hn; omega)

private lemma mvPolynomial_pderiv_totalDegree_le_aux {d : ℕ} (α : Fin d)
    (P : MvPolynomial (Fin d) ℝ) : (MvPolynomial.pderiv α P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro e he
  have hex : ∃ s ∈ P.support, e = s - Finsupp.single α 1 := by
    by_contra! hnone
    refine (MvPolynomial.mem_support_iff.mp he) ?_
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun s hs ↦ by
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hnone s hs)]
  obtain ⟨s, hs, rfl⟩ := hex
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  simp only [Finsupp.sum_fintype _ (fun _ (n : ℕ) ↦ n) (fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _

private lemma prod_X_eq_hermitePolyTensor_sub {d : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin d), ∃ R : MvPolynomial (Fin d) ℝ,
      (R = 0 ∨ R.totalDegree < k) ∧
        ∏ j : Fin k, MvPolynomial.X (idx j) = hermitePolyTensor k idx 1 - R
  | 0, _ => ⟨0, Or.inl rfl, by simp [hermitePolyTensor_zero]⟩
  | 1, idx => ⟨0, Or.inl rfl, by
      have h1 : idx = ![idx 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
      rw [Fin.prod_univ_one]; conv_rhs => rw [h1, hermitePolyTensor_one, sub_zero]⟩
  | k + 2, idx => by
      obtain ⟨R, hR, hR_eq⟩ := prod_X_eq_hermitePolyTensor_sub (k + 1) (Fin.tail idx)
      let D := MvPolynomial.pderiv (idx 0) (hermitePolyTensor (k + 1) (Fin.tail idx) 1)
      refine ⟨MvPolynomial.X (idx 0) * R - D, Or.inr ?_, ?_⟩
      · have hD : D.totalDegree ≤ k + 1 :=
          (mvPolynomial_pderiv_totalDegree_le_aux (idx 0) _).trans
            (hermitePolyTensor_totalDegree_le (k + 1) (Fin.tail idx) 1)
        have hXR : (MvPolynomial.X (idx 0) * R).totalDegree ≤ k + 1 := by
          rcases hR with rfl | hR_lt
          · simp
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_X]; omega
        exact (MvPolynomial.totalDegree_sub _ _).trans_lt (Nat.lt_succ_of_le (max_le hXR hD))
      · rw [Fin.prod_univ_succ, show (∏ i : Fin (k + 1), MvPolynomial.X (idx i.succ)) =
            ∏ j : Fin (k + 1), MvPolynomial.X (Fin.tail idx j) from rfl, hR_eq]
        conv_rhs => rw [hermitePolyTensor_succ, hermiteStep_def, MvPolynomial.C_1, one_mul]
        dsimp [D]; ring

private lemma exists_tuple_monomial_eq {d : ℕ} :
    ∀ (k : ℕ) (e : Fin d →₀ ℕ), ∑ c : Fin d, e c = k →
      ∃ idx : Fin k → Fin d, MvPolynomial.monomial e (1 : ℝ) = ∏ j : Fin k, MvPolynomial.X (idx j)
  | 0, e, he => by
    have he0 : e = 0 := Finsupp.ext fun c ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans_eq he)
    subst he0; exact ⟨Fin.elim0, by simp⟩
  | k + 1, e, he => by
    have hne : ∃ c : Fin d, 0 < e c := by
      by_contra! hall
      have h0 : ∑ c : Fin d, e c = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Nat.eq_zero_of_le_zero (hall c)
      omega
    obtain ⟨c₀, hc₀⟩ := hne
    let e' : Fin d →₀ ℕ := e - Finsupp.single c₀ 1
    have he_add : Finsupp.single c₀ 1 + e' = e := Finsupp.ext fun c ↦ by
      by_cases hc : c = c₀
      · subst hc
        simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [e', hc]
    have hsum' : ∑ c : Fin d, e' c = k := by
      have hs := congrArg (fun f : Fin d →₀ ℕ ↦ ∑ c : Fin d, f c) he_add
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib] at hs
      have h1 : (∑ c : Fin d, Finsupp.single c₀ (1 : ℕ) c) = 1 := by simp [Finsupp.single_apply]
      omega
    obtain ⟨idx', hidx'⟩ := exists_tuple_monomial_eq k e' hsum'
    refine ⟨Fin.cons c₀ idx', ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]
    rw [← hidx', ← pow_one (MvPolynomial.X c₀), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, he_add]

/-- Continuous Gaussian moment pairing of a Grad--Hermite expansion of order `N` against any
polynomial `P` of total degree `≤ N`. -/
theorem integral_poly_mul_gradHermite_eq_momentEval {d N : ℕ}
    (M : (n : ℕ) → (Fin n → Fin d) → ℝ) :
    ∀ (m : ℕ), m ≤ N → ∀ (P : MvPolynomial (Fin d) ℝ), P.totalDegree ≤ m →
      (∫ y : Fin d → ℝ, MvPolynomial.eval y P *
          ∑ n ∈ Finset.range (N + 1),
            gradHermiteTerm (fun n i ↦ hermiteCoeffFromMoments M n i 1) 1 n (WithLp.toLp 2 y)
          ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1))) = momentEval M P := by
  let a := fun n i ↦ hermiteCoeffFromMoments M n i 1
  let G : (Fin d → ℝ) → ℝ :=
    fun y ↦ ∑ n ∈ Finset.range (N + 1), gradHermiteTerm a 1 n (WithLp.toLp 2 y)
  intro m hm P hP
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    have hP_sum :
        P = ∑ e ∈ P.support, MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e 1 := by
      conv_lhs => rw [P.as_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
    have hL : (∫ y : Fin d → ℝ, MvPolynomial.eval y P * G y
          ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1))) =
        ∑ e ∈ P.support, P.coeff e * ∫ y : Fin d → ℝ,
          MvPolynomial.eval y (MvPolynomial.monomial e 1) * G y
            ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) := by
      have hfn : (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P * G y) = fun y ↦
          ∑ e ∈ P.support,
            P.coeff e * (MvPolynomial.eval y (MvPolynomial.monomial e 1) * G y) := by
        ext y; conv_lhs => rw [hP_sum]
        simp only [map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfn, integral_finsetSum _ fun _ _ ↦ (integrable_poly_mul_gradHermite a _).const_mul _]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    have hR : momentEval M P =
        ∑ e ∈ P.support, P.coeff e * momentEval M (MvPolynomial.monomial e 1) := by
      conv_lhs => rw [hP_sum]; rw [momentEval_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ momentEval_C_mul M _ _
    rw [hL, hR]; refine Finset.sum_congr rfl fun e he ↦ ?_; congr 1
    have hk_le : ∑ c : Fin d, e c ≤ m := by
      have hle := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ (fun _ (r : ℕ) ↦ r) (fun _ ↦ rfl)] at hle; exact hle.trans hP
    obtain ⟨idx, hidx⟩ := exists_tuple_monomial_eq (∑ c : Fin d, e c) e rfl
    obtain ⟨R, hR, hR_eq⟩ := prod_X_eq_hermitePolyTensor_sub (∑ c : Fin d, e c) idx
    rw [hidx, hR_eq]
    have hH : (∫ y : Fin d → ℝ, MvPolynomial.eval y (hermitePolyTensor (∑ c : Fin d, e c) idx 1) *
          G y ∂(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1))) =
        momentEval M (hermitePolyTensor (∑ c : Fin d, e c) idx 1) := by
      rw [← hermiteCoeffFromMoments_def]
      simpa only [hk_le.trans hm, ↓reduceIte] using
        integral_hermitePolyTensor_mul_gradHermite_eq (N := N) (M := M) idx
    rcases hR with rfl | hR_lt
    · simpa only [sub_zero] using hH
    · have hsub : (fun y : Fin d → ℝ ↦
            MvPolynomial.eval y (hermitePolyTensor (∑ c : Fin d, e c) idx 1 - R) * G y) =
          fun y ↦ MvPolynomial.eval y (hermitePolyTensor (∑ c : Fin d, e c) idx 1) * G y -
            MvPolynomial.eval y R * G y := funext fun y ↦ by rw [map_sub]; ring
      rw [hsub,
        integral_sub (integrable_poly_mul_gradHermite a _) (integrable_poly_mul_gradHermite a _),
        hH, ih R.totalDegree (hR_lt.trans_le hk_le) (by omega) R le_rfl, momentEval_sub]

private lemma prod_X_degreeOf_le {d : ℕ} (m : ℕ) (idx : Fin m → Fin d) (c : Fin d) :
    (∏ j : Fin m, (MvPolynomial.X (idx j) : MvPolynomial (Fin d) ℝ)).degreeOf c ≤ m := by
  refine (MvPolynomial.degreeOf_prod_le c Finset.univ _).trans ?_
  simp only [MvPolynomial.degreeOf_X, Finset.sum_boole, Nat.cast_id]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private lemma prod_X_totalDegree_le {d : ℕ} :
    ∀ (m : ℕ) (idx : Fin m → Fin d),
      (∏ j : Fin m, (MvPolynomial.X (idx j) : MvPolynomial (Fin d) ℝ)).totalDegree ≤ m
  | 0, _ => by simp
  | m + 1, idx => by
    rw [Fin.prod_univ_succ]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    exact (Nat.add_le_add_left (prod_X_totalDegree_le m (Fin.tail idx)) 1).trans_eq
      (Nat.add_comm 1 m)

/-- Tensor-product Gauss--Hermite quadrature exactness for Grad--Hermite expansions of order `N`
when `N + 1 ≤ Q` and `0 < Q`. -/
theorem tensorGaussHermiteEval_gradHermite_moment_exact {N Q m : ℕ} (hQ : 0 < Q)
    (hNQ : N + 1 ≤ Q) (hm : m ≤ N) {M : (n : ℕ) → (Fin n → Fin 2) → ℝ}
    (hM : IsSymmetricMoments M N) (idx : Fin m → Fin 2) :
    Quadrature.tensorGaussHermiteEval ![Q, Q]
        (fun y ↦ (∏ j : Fin m, y (idx j)) *
          ∑ n ∈ Finset.range (N + 1),
            gradHermiteTerm (fun n i ↦ hermiteCoeffFromMoments M n i 1) 1 n (WithLp.toLp 2 y)) =
      M m idx := by
  obtain ⟨G, hG_deg, hG_eval⟩ :=
    gradHermite_poly_rep (fun n i ↦ hermiteCoeffFromMoments M n i 1) (N := N) (d := 2)
  let P : MvPolynomial (Fin 2) ℝ := ∏ j : Fin m, MvPolynomial.X (idx j)
  have hP_deg : ∀ c : Fin 2, (P * G).degreeOf c ≤ 2 * ![Q, Q] c - 1 := fun c ↦
    (MvPolynomial.degreeOf_mul_le c P G).trans
      ((add_le_add (prod_X_degreeOf_le m idx c) (hG_deg c)).trans
        (by fin_cases c <;> dsimp <;> omega))
  have hfun : (fun y : Fin 2 → ℝ ↦ (∏ j : Fin m, y (idx j)) *
      ∑ n ∈ Finset.range (N + 1), gradHermiteTerm (fun n i ↦ hermiteCoeffFromMoments M n i 1) 1 n
        (WithLp.toLp 2 y)) = fun y ↦ MvPolynomial.eval y (P * G) := by
    ext y; rw [MvPolynomial.eval_mul, hG_eval (WithLp.toLp 2 y)]; simp [P, map_prod]
  rw [hfun, Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le (N := ![Q, Q])
    (fun k ↦ by fin_cases k <;> exact hQ) hP_deg]
  rw [show (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (P * G)) = fun y ↦
      MvPolynomial.eval y P * ∑ n ∈ Finset.range (N + 1),
        gradHermiteTerm (fun n i ↦ hermiteCoeffFromMoments M n i 1) 1 n (WithLp.toLp 2 y) from
    funext fun y ↦ by rw [MvPolynomial.eval_mul, hG_eval (WithLp.toLp 2 y)],
    integral_poly_mul_gradHermite_eq_momentEval M m hm P (prod_X_totalDegree_le m idx),
    momentEval_prod_X hm hM idx]

private lemma lattice_gradHermite_moment_exact {Q n N m : ℕ} (hQ : 0 < Q) (hNQ : N + 1 ≤ Q)
    (hm : m ≤ N) {w : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hsum : ∀ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∑ i : Fin n, w i • F (v i) =
        Quadrature.tensorGaussHermiteEval ![Q, Q] (fun y ↦ F (WithLp.toLp 2 y)))
    {M : (k : ℕ) → (Fin k → Fin 2) → ℝ} (hM : IsSymmetricMoments M N) (idx : Fin m → Fin 2) :
    ∑ i : Fin n, (∏ j : Fin m, v i (idx j)) *
        gradHermiteExpansion N (fun k i' ↦ hermiteCoeffFromMoments M k i' 1) 1 (w i) (v i) =
      M m idx := by
  let a := fun k i' ↦ hermiteCoeffFromMoments M k i' 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (∏ j : Fin m, z (idx j)) * ∑ k ∈ Finset.range (N + 1), gradHermiteTerm a 1 k z
  rw [show (∑ i : Fin n, (∏ j : Fin m, v i (idx j)) * gradHermiteExpansion N a 1 (w i) (v i)) =
      ∑ i : Fin n, w i • F (v i) from Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [F]; rw [gradHermiteExpansion_apply, smul_eq_mul]; ring,
    hsum F]
  exact tensorGaussHermiteEval_gradHermite_moment_exact hQ hNQ hm hM idx

theorem d2q16_gradHermite_moment_exact {N m : ℕ} (hN : N ≤ 3) (hm : m ≤ N)
    {M : (n : ℕ) → (Fin n → Fin 2) → ℝ} (hM : IsSymmetricMoments M N) (idx : Fin m → Fin 2) :
    ∑ i : Fin 16, (∏ j : Fin m, d2q16Nodes i (idx j)) *
        gradHermiteExpansion N (fun n i' ↦ hermiteCoeffFromMoments M n i' 1) 1
          (d2q16Weights i) (d2q16Nodes i) = M m idx :=
  lattice_gradHermite_moment_exact (by decide) (by omega) hm d2q16_sum_eq_tensorGaussHermiteEval
    hM idx

theorem d2q25_gradHermite_moment_exact {N m : ℕ} (hN : N ≤ 4) (hm : m ≤ N)
    {M : (n : ℕ) → (Fin n → Fin 2) → ℝ} (hM : IsSymmetricMoments M N) (idx : Fin m → Fin 2) :
    ∑ i : Fin 25, (∏ j : Fin m, d2q25Nodes i (idx j)) *
        gradHermiteExpansion N (fun n i' ↦ hermiteCoeffFromMoments M n i' 1) 1
          (d2q25Weights i) (d2q25Nodes i) = M m idx :=
  lattice_gradHermite_moment_exact (by decide) (by omega) hm d2q25_sum_eq_tensorGaussHermiteEval
    hM idx

/-! ### 4. Appendix F: Direct parametrization, Split II equivalence, and Split I elevation -/

/-- Direct parametrization of discrete `g`-equilibria from `f`-equilibria under splits `I`
and `II` (`_main.tex:2722-2739`, displays at `2728, 2734`). -/
def directParamGEq (split : EnergySplit) (d Q : ℕ) (R Cᵥ T : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEquil : Fin Q → ℝ) (i : Fin Q) : ℝ :=
  match split with
  | .totalEnergy => (specificNonTransEnergy d R Cᵥ T + ‖v i‖ ^ 2 / 2) * fEquil i
  | .internalNonTranslational => specificNonTransEnergy d R Cᵥ T * fEquil i

@[simp, grind =] theorem directParamGEq_totalEnergy (d Q : ℕ) (R Cᵥ T : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEquil : Fin Q → ℝ) (i : Fin Q) :
    directParamGEq .totalEnergy d Q R Cᵥ T v fEquil i =
      (specificNonTransEnergy d R Cᵥ T + ‖v i‖ ^ 2 / 2) * fEquil i :=
  directParamGEq.eq_1 d Q R Cᵥ T v fEquil i

@[simp, grind =] theorem directParamGEq_internalNonTranslational (d Q : ℕ) (R Cᵥ T : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEquil : Fin Q → ℝ) (i : Fin Q) :
    directParamGEq .internalNonTranslational d Q R Cᵥ T v fEquil i =
      specificNonTransEnergy d R Cᵥ T * fEquil i :=
  directParamGEq.eq_2 d Q R Cᵥ T v fEquil i

theorem directParamGEq_def (split : EnergySplit) (d Q : ℕ) (R Cᵥ T : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEquil : Fin Q → ℝ) (i : Fin Q) :
    directParamGEq split d Q R Cᵥ T v fEquil i = match split with
      | .totalEnergy => (specificNonTransEnergy d R Cᵥ T + ‖v i‖ ^ 2 / 2) * fEquil i
      | .internalNonTranslational => specificNonTransEnergy d R Cᵥ T * fEquil i := by
  cases split <;> simp

/-- Split II moment equivalence: under `internalNonTranslational`, `directParamGEq` recovers
moments 0--2 of `gEq`, `discEnergy`, `discEnergyFlux`, and the second energy-flux tensor directly
from `fEquil` moments of orders 0--2, 0--3, and 2--4 respectively. -/
theorem directParamGEq_internalNonTranslational_moments (d Q : ℕ) (R Cᵥ T : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEquil : Fin Q → ℝ) :
    let gEquil := directParamGEq .internalNonTranslational d Q R Cᵥ T v fEquil
    discM0 gEquil = specificNonTransEnergy d R Cᵥ T * discM0 fEquil ∧
    (∀ α : Fin d, discM1 v gEquil α = specificNonTransEnergy d R Cᵥ T * discM1 v fEquil α) ∧
    (∀ α β : Fin d, discM2 v gEquil α β = specificNonTransEnergy d R Cᵥ T * discM2 v fEquil α β) ∧
    discEnergy .internalNonTranslational v fEquil gEquil =
      specificNonTransEnergy d R Cᵥ T * discM0 fEquil + (1 / 2 : ℝ) * discTraceM2 v fEquil ∧
    (∀ α : Fin d, discEnergyFlux .internalNonTranslational v fEquil gEquil α =
      specificNonTransEnergy d R Cᵥ T * discM1 v fEquil α +
        (1 / 2 : ℝ) * discM3Contracted v fEquil α) ∧
    (∀ α β : Fin d,
      discM2 v gEquil α β + (1 / 2 : ℝ) * ∑ i : Fin Q, v i α * v i β * ‖v i‖ ^ 2 * fEquil i =
        specificNonTransEnergy d R Cᵥ T * discM2 v fEquil α β +
          (1 / 2 : ℝ) * ∑ γ : Fin d, discM4 v fEquil α β γ γ) := by
  intro gEquil
  have hm0 : discM0 gEquil = specificNonTransEnergy d R Cᵥ T * discM0 fEquil := by
    simp only [discM0_def, gEquil, directParamGEq_internalNonTranslational, Finset.mul_sum]
  have hm1 : ∀ α : Fin d, discM1 v gEquil α =
      specificNonTransEnergy d R Cᵥ T * discM1 v fEquil α := fun α ↦ by
    simp only [discM1_apply, gEquil, directParamGEq_internalNonTranslational, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm2 : ∀ α β : Fin d, discM2 v gEquil α β =
      specificNonTransEnergy d R Cᵥ T * discM2 v fEquil α β := fun α β ↦ by
    simp only [discM2_def, gEquil, directParamGEq_internalNonTranslational, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hm0, hm1, hm2, by rw [discEnergy_internalNonTranslational, hm0],
    fun α ↦ by rw [discEnergyFlux_internalNonTranslational_apply, hm1 α], fun α β ↦ ?_⟩
  rw [hm2 α β]; congr 2; simp_rw [discM4_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem directParamGEq_internalNonTranslational_exact (d Q : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) (v : Fin Q → EuclideanSpace ℝ (Fin d))
    (fEquil : Fin Q → ℝ) (h0 : discM0 fEquil = ρ) (h1 : discM1 v fEquil = ρ • u)
    (h2 : ∀ α β : Fin d,
      discM2 v fEquil α β = ρ * u α * u β + ρ * R * T * (if α = β then 1 else 0)) :
    let gEquil := directParamGEq .internalNonTranslational d Q R Cᵥ T v fEquil
    discM0 gEquil = ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) ∧
    (∀ α : Fin d, discM1 v gEquil α = ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * u α) ∧
    (∀ α β : Fin d, discM2 v gEquil α β =
      ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * (u α * u β + R * T * (if α = β then 1 else 0))) ∧
    discEnergy .internalNonTranslational v fEquil gEquil = totalEnergy ρ Cᵥ T u := by
  intro gEquil
  obtain ⟨hm0, hm1, hm2, hen, -, -⟩ :=
    directParamGEq_internalNonTranslational_moments d Q R Cᵥ T v fEquil
  have htr : discTraceM2 v fEquil = ρ * ‖u‖ ^ 2 + (d : ℝ) * ρ * R * T := by
    rw [discTraceM2_def]; simp_rw [h2]
    simp only [Finset.sum_add_distrib, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    rw [show ∑ x : Fin d, ρ * u x * u x = ∑ x : Fin d, ρ * (u x ^ 2) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have h1c : ∀ α : Fin d, discM1 v fEquil α = ρ * u α := fun α ↦ by
    rw [h1, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hm0, h0, specificNonTransEnergy_def]; ring,
    fun α ↦ by rw [hm1 α, h1c α, specificNonTransEnergy_def]; ring,
    fun α β ↦ by rw [hm2 α β, h2 α β, specificNonTransEnergy_def]; ring,
    by rw [hen, h0, htr, specificNonTransEnergy_def, totalEnergy_def]; ring⟩

/-- Split I direct-parametrization second moment identity (`_main.tex:2728, 2737-2739`). -/
theorem discM2_directParamGEq_totalEnergy (d Q : ℕ) (R Cᵥ T : ℝ)
    (v : Fin Q → EuclideanSpace ℝ (Fin d)) (fEquil : Fin Q → ℝ) (α β : Fin d) :
    discM2 v (directParamGEq .totalEnergy d Q R Cᵥ T v fEquil) α β =
      specificNonTransEnergy d R Cᵥ T * discM2 v fEquil α β +
        (1 / 2 : ℝ) * ∑ γ : Fin d, discM4 v fEquil α β γ γ := by
  rw [discM2_def, discM2_def]
  simp only [directParamGEq_totalEnergy, add_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp_rw [discM4_def]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Centered Maxwell--Boltzmann equilibrium moment tensor at rest (`u = 0, R = 1, T = θ`). -/
def restEqMoments (d : ℕ) (ρ θ : ℝ) (k : ℕ) (idx : Fin k → Fin d) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), (∏ j : Fin k, v (idx j)) * fEq d ρ 0 1 θ v

theorem restEqMoments_def (d : ℕ) (ρ θ : ℝ) (k : ℕ) :
    restEqMoments d ρ θ k =
      fun idx ↦ ∫ v : EuclideanSpace ℝ (Fin d), (∏ j : Fin k, v (idx j)) * fEq d ρ 0 1 θ v :=
  funext fun idx ↦ restEqMoments.eq_1 d ρ θ k idx

theorem restEqMoments_apply (d : ℕ) (ρ θ : ℝ) (k : ℕ) (idx : Fin k → Fin d) :
    restEqMoments d ρ θ k idx =
      ∫ v : EuclideanSpace ℝ (Fin d), (∏ j : Fin k, v (idx j)) * fEq d ρ 0 1 θ v :=
  restEqMoments.eq_1 d ρ θ k idx

theorem restEqMoments_isSymmetric (d : ℕ) (ρ θ : ℝ) (N : ℕ) :
    IsSymmetricMoments (restEqMoments d ρ θ) N := by
  rw [IsSymmetricMoments_def]; intro k _ σ idx; simp only [restEqMoments_apply]
  congr 1; ext v; congr 1
  exact Fintype.prod_equiv σ (fun j ↦ v (idx (σ j))) (fun j ↦ v (idx j)) (fun _ ↦ rfl)

theorem restEqMoments_zero (d : ℕ) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (idx : Fin 0 → Fin d) :
    restEqMoments d ρ θ 0 idx = ρ := by
  rw [restEqMoments_apply]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, fEq_apply]
  exact KineticTransport.integral_maxwellian d ρ 0 hθ

theorem restEqMoments_one (d : ℕ) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (α : Fin d) :
    restEqMoments d ρ θ 1 ![α] = 0 := by
  simpa [restEqMoments_apply, fEq_apply] using
    KineticTransport.integral_coord_mul_maxwellian d ρ 0 hθ α

theorem restEqMoments_two (d : ℕ) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (α β : Fin d) :
    restEqMoments d ρ θ 2 ![α, β] = ρ * θ * (if α = β then 1 else 0) := by
  have h := KineticTransport.integral_coord_mul_coord_mul_maxwellian d ρ 0 hθ α β
  simp only [PiLp.zero_apply, mul_zero, zero_add] at h
  simpa [restEqMoments_apply, Fin.prod_univ_two, mul_assoc, fEq_apply, mul_comm] using
    h.trans (by split_ifs <;> ring)

theorem restEqMoments_three (d : ℕ) (ρ θ : ℝ) (α β γ : Fin d) :
    restEqMoments d ρ θ 3 ![α, β, γ] = 0 := by
  have hneg := integral_neg_eq_self
    (fun v : EuclideanSpace ℝ (Fin d) ↦ v α * v β * v γ * fEq d ρ 0 1 θ v) volume
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (-v) α * (-v) β * (-v) γ * fEq d ρ 0 1 θ (-v)) =
      fun v ↦ -(v α * v β * v γ * fEq d ρ 0 1 θ v) := by
    ext v
    simp only [PiLp.neg_apply, fEq_apply, KineticTransport.maxwellian_apply, sub_zero, norm_neg]
    ring
  rw [heq, integral_neg] at hneg
  have h0 : ![α, β, γ] 0 = α := rfl; have h1 : ![α, β, γ] 1 = β := rfl
  have h2 : ![α, β, γ] 2 = γ := rfl
  rw [restEqMoments_apply]; simp only [Fin.prod_univ_three, h0, h1, h2]; linarith

theorem restEqMoments_four (d : ℕ) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (α β γ δ : Fin d) :
    restEqMoments d ρ θ 4 ![α, β, γ, δ] =
      ρ * θ ^ 2 * ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
        (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
        (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) := by
  let vθ : ℝ≥0 := ⟨θ, hθ.le⟩
  have hvθ : vθ ≠ 0 := ne_of_apply_ne NNReal.toReal hθ.ne'
  have hvθ_coe : (vθ : ℝ) = θ := rfl
  let e : Fin d → ℕ := fun c ↦ (if c = α then 1 else 0) + (if c = β then 1 else 0) +
    (if c = γ then 1 else 0) + (if c = δ then 1 else 0)
  have hprod_single : ∀ (a : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      (∏ c : Fin d, v c ^ (if c = a then 1 else 0)) = v a := fun a v ↦ by
    rw [Finset.prod_eq_single a (fun c _ hc ↦ by simp [hc])
      (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pow_one]
  have h0 : ![α, β, γ, δ] 0 = α := rfl; have h1 : ![α, β, γ, δ] 1 = β := rfl
  have h2 : ![α, β, γ, δ] 2 = γ := rfl; have h3 : ![α, β, γ, δ] 3 = δ := rfl
  have hfn : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (∏ j : Fin 4, v (![α, β, γ, δ] j)) * fEq d ρ 0 1 θ v) =
      fun v ↦ (∏ c : Fin d, v c ^ e c) * fEq d ρ 0 1 (vθ : ℝ) v := by
    ext v; simp only [Fin.prod_univ_four, h0, h1, h2, h3, e, pow_add, Finset.prod_mul_distrib,
      hprod_single, hvθ_coe]
  rw [restEqMoments_apply, hfn, integral_fEq_prod_pow ρ hvθ e]
  let J : ℕ → ℝ := fun m ↦ ∫ x : ℝ, x ^ m ∂(gaussianReal 0 vθ)
  have hJ0 : J 0 = 1 := by simp [J]
  have hJ1 : J 1 = 0 := by simp [J]
  have hJ2 : J 2 = θ := by
    simpa [J, hvθ_coe] using TauCeti.Probability.integral_sq_gaussianReal 0 vθ
  have hJ4 : J 4 = 3 * θ ^ 2 := by
    simpa [J, hvθ_coe] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 vθ
  have hodd : ∀ c : Fin d, e c = 1 → (∏ c' : Fin d, J (e c')) = 0 := fun c hc ↦
    Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hc, hJ1])
  have hpair : ∀ {p q : Fin d}, p ≠ q → e p = 2 → e q = 2 →
      (∀ c, c ≠ p → c ≠ q → e c = 0) → (∏ c : Fin d, J (e c)) = θ ^ 2 :=
    fun {p q} hpq hep heq hr ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
        hep, heq, hJ2, Finset.prod_eq_one fun c hc ↦ by
          rw [hr c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            (Finset.mem_erase.mp hc).1, hJ0]]
      ring
  have hmain : (∏ c : Fin d, J (e c)) = θ ^ 2 *
      ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
        (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
        (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) := by
    rcases eq_or_ne α β with rfl | hαβ
    · rcases eq_or_ne γ δ with rfl | hγδ
      · rcases eq_or_ne α γ with rfl | hαγ
        · rw [Finset.prod_eq_single α (fun c _ hc ↦ by rw [show e c = 0 by simp [e, hc], hJ0])
            (fun h ↦ absurd (Finset.mem_univ α) h), show e α = 4 by simp [e], hJ4]; simp; ring
        · rw [hpair hαγ (by simp [e, hαγ]) (by simp [e, hαγ.symm])
            (fun c h1 h2 ↦ by simp [e, h1, h2])]; simp [hαγ]
      · rcases eq_or_ne α γ with rfl | hαγ
        · rw [hodd δ (by simp [e, hγδ.symm])]; simp [hγδ]
        · rw [hodd γ (by simp [e, hαγ.symm, hγδ])]; simp [hαγ, hγδ]
    · rcases eq_or_ne α γ with rfl | hαγ
      · rcases eq_or_ne β δ with rfl | hβδ
        · rw [hpair hαβ (by simp [e, hαβ]) (by simp [e, hαβ.symm])
            (fun c h1 h2 ↦ by simp [e, h1, h2])]; simp [hαβ, Ne.symm hαβ]
        · rw [hodd β (by simp [e, hαβ.symm, hβδ])]; simp [hαβ, hβδ, Ne.symm hαβ]
      · rcases eq_or_ne α δ with rfl | hαδ
        · rcases eq_or_ne β γ with rfl | hβγ
          · rw [hpair hαβ (by simp [e, hαβ]) (by simp [e, hαβ.symm])
              (fun c h1 h2 ↦ by simp [e, h1, h2])]; simp [hαβ, Ne.symm hαβ]
          · rw [hodd β (by simp [e, hαβ.symm, hβγ])]; simp [hαβ, hβγ, Ne.symm hαβ]
        · rw [hodd α (by simp [e, hαβ, hαγ, hαδ])]; simp [hαβ, hαγ, hαδ]
  change ρ * (∏ c : Fin d, J (e c)) = _; rw [hmain]; ring

/-- The fourth-order equilibrium Hermite coefficient at `(u = 0, R = 1, T = θ)` is proportional
to `(θ - 1)^2`, forcing `N ≥ 4` and `Q ≥ 5` under `directParamGEq .totalEnergy`. -/
theorem restEqMoments_hermiteCoeff_four (d : ℕ) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (α β γ δ : Fin d) :
    hermiteCoeffFromMoments (restEqMoments d ρ θ) 4 ![α, β, γ, δ] 1 =
      ρ * (θ - 1) ^ 2 * ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
        (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
        (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) := by
  have h2 : ∀ a b : Fin d, hermiteCoeffFromMoments (restEqMoments d ρ θ) 2 ![a, b] 1 =
      ρ * (θ - 1) * (if a = b then 1 else 0) := fun a b ↦ by
    rw [hermiteCoeffFromMoments_two (restEqMoments_isSymmetric d ρ θ 2), restEqMoments_two d ρ hθ,
      hermiteCoeffFromMoments_zero, restEqMoments_zero d ρ hθ]; ring
  rw [hermiteCoeffFromMoments_four (restEqMoments_isSymmetric d ρ θ 4), restEqMoments_four d ρ hθ,
    h2, h2, h2, h2, h2, h2, hermiteCoeffFromMoments_zero, restEqMoments_zero d ρ hθ]; ring

/-- **Split I direct-parametrization failure at `N = 3` (`_main.tex:2737-2739`)**:
although `N = 3` on D2Q16 matches `fEq` up to order 3, it misses `M_4(fEq)_{0000}` by
`3 ρ (θ - 1)²` and therefore misses `M_2(directParamGEq .totalEnergy)_{00}` by `2 ρ (θ - 1)²`
whenever `ρ ≠ 0` and `θ ≠ 1`. -/
theorem splitI_order3_truncation_fails (ρ Cᵥ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    let a := fun n idx ↦ hermiteCoeffFromMoments (restEqMoments 2 ρ θ) n idx 1
    let f3 : Fin 16 → ℝ := fun i ↦ gradHermiteExpansion 3 a 1 (d2q16Weights i) (d2q16Nodes i)
    let g3 := directParamGEq .totalEnergy 2 16 1 Cᵥ θ d2q16Nodes f3
    discM4 d2q16Nodes f3 0 0 0 0 = 3 * ρ * (2 * θ - 1) ∧
    restEqMoments 2 ρ θ 4 ![0, 0, 0, 0] - discM4 d2q16Nodes f3 0 0 0 0 = 3 * ρ * (θ - 1) ^ 2 ∧
    discM2 d2q16Nodes g3 0 0 = ρ * (Cᵥ + 1) * θ ^ 2 - 2 * ρ * (θ - 1) ^ 2 ∧
    (ρ ≠ 0 → θ ≠ 1 →
      discM4 d2q16Nodes f3 0 0 0 0 ≠ restEqMoments 2 ρ θ 4 ![0, 0, 0, 0] ∧
      discM2 d2q16Nodes g3 0 0 ≠ ρ * (Cᵥ + 1) * θ ^ 2) := by
  intro a f3 g3
  obtain ⟨G, hG_deg, hG_eval⟩ := gradHermite_poly_rep a (N := 3) (d := 2)
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let I : MvPolynomial (Fin 2) ℝ → ℝ := fun P ↦ ∫ y, MvPolynomial.eval y P *
    ∑ n ∈ Finset.range 4, gradHermiteTerm a 1 n (WithLp.toLp 2 y) ∂μ
  have hI_add : ∀ P Q, I (P + Q) = I P + I Q := fun P Q ↦ by
    simp only [I, MvPolynomial.eval_add, add_mul]
    exact integral_add (integrable_poly_mul_gradHermite a P) (integrable_poly_mul_gradHermite a Q)
  have hI_cmul : ∀ r P, I (MvPolynomial.C r * P) = r * I P := fun r P ↦ by
    simp only [I, MvPolynomial.eval_mul, MvPolynomial.eval_C, mul_assoc]
    exact integral_const_mul r _
  have hH4 : ∀ idx, I (hermitePolyTensor 4 idx 1) = 0 := fun idx ↦ by
    simpa [I, a] using integral_hermitePolyTensor_mul_gradHermite_eq (N := 3)
      (M := restEqMoments 2 ρ θ) idx
  have hH2 : ∀ α : Fin 2, I (hermitePolyTensor 2 ![α, α] 1) = ρ * (θ - 1) := fun α ↦ by
    have h := integral_hermitePolyTensor_mul_gradHermite_eq (N := 3)
      (M := restEqMoments 2 ρ θ) ![α, α]
    have h23 : 2 ≤ 3 := by decide
    simp only [h23, ↓reduceIte, hermiteCoeffFromMoments_two
      (restEqMoments_isSymmetric 2 ρ θ 2), restEqMoments_two 2 ρ hθ,
      hermiteCoeffFromMoments_zero, restEqMoments_zero 2 ρ hθ] at h
    simpa [I, a] using h.trans (by simp; ring)
  have hH0 : I (hermitePolyTensor 0 (Fin.elim0 : Fin 0 → Fin 2) 1) = ρ := by
    have h := integral_hermitePolyTensor_mul_gradHermite_eq (N := 3)
      (M := restEqMoments 2 ρ θ) (Fin.elim0 : Fin 0 → Fin 2)
    have h03 : 0 ≤ 3 := by decide
    simp only [h03, ↓reduceIte, hermiteCoeffFromMoments_zero,
      restEqMoments_zero 2 ρ hθ] at h
    simpa [I, a] using h
  have heval_poly : ∀ P : MvPolynomial (Fin 2) ℝ, P.degreeOf 0 ≤ 4 → P.degreeOf 1 ≤ 4 →
      ∑ i : Fin 16, MvPolynomial.eval (d2q16Nodes i).ofLp P * f3 i = I P := fun P hP0 hP1 ↦ by
    have hlhs : (∑ i : Fin 16, MvPolynomial.eval (d2q16Nodes i).ofLp P * f3 i) =
        ∑ i : Fin 16, d2q16Weights i * MvPolynomial.eval (d2q16Nodes i).ofLp (P * G) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [f3, gradHermiteExpansion_apply, MvPolynomial.eval_mul, hG_eval (d2q16Nodes i)]
        ring
    have hrhs : I P = ∫ y : Fin 2 → ℝ, MvPolynomial.eval y (P * G) ∂μ := by
      dsimp only [I]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [MvPolynomial.eval_mul, ← hG_eval (WithLp.toLp 2 y)]
    rw [hlhs, hrhs, d2q16_mvPolynomial_exact
      ((MvPolynomial.degreeOf_mul_le 0 P G).trans (by have := hG_deg 0; omega))
      ((MvPolynomial.degreeOf_mul_le 1 P G).trans (by have := hG_deg 1; omega))]
  have hx4 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 4 =
      hermitePolyTensor 4 ![0, 0, 0, 0] 1 + MvPolynomial.C 6 * hermitePolyTensor 2 ![0, 0] 1 +
        MvPolynomial.C 3 * hermitePolyTensor 0 Fin.elim0 1 := by
    rw [hermitePolyTensor_four, hermitePolyTensor_two, hermitePolyTensor_zero]
    simp only [↓reduceIte, MvPolynomial.C_1, one_pow, mul_one, one_mul, map_ofNat]; ring
  have hx22 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * MvPolynomial.X 1 ^ 2 =
      hermitePolyTensor 4 ![0, 0, 1, 1] 1 + hermitePolyTensor 2 ![0, 0] 1 +
        hermitePolyTensor 2 ![1, 1] 1 + hermitePolyTensor 0 Fin.elim0 1 := by
    rw [hermitePolyTensor_four, hermitePolyTensor_two, hermitePolyTensor_two,
      hermitePolyTensor_zero]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one, MvPolynomial.C_1, MvPolynomial.C_0, one_pow,
      mul_one, one_mul, mul_zero, add_zero]; ring
  have hXdeg : ∀ (k : Fin 2) (m : ℕ) (c : Fin 2),
      ((MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) ^ m).degreeOf c ≤ m := fun k m c ↦
    (MvPolynomial.degreeOf_pow_le _ _ _).trans
      (by rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega)
  have hm4_0000 : discM4 d2q16Nodes f3 0 0 0 0 = 3 * ρ * (2 * θ - 1) := by
    have hsum : discM4 d2q16Nodes f3 0 0 0 0 =
        ∑ i : Fin 16, MvPolynomial.eval (d2q16Nodes i).ofLp (MvPolynomial.X 0 ^ 4) * f3 i := by
      rw [discM4_def]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [map_pow, MvPolynomial.eval_X]; ring
    rw [hsum, heval_poly _ (hXdeg 0 4 0) (hXdeg 0 4 1), hx4, hI_add, hI_add, hI_cmul, hI_cmul,
      hH4, hH2 0, hH0]; ring
  have hm4_0011 : discM4 d2q16Nodes f3 0 0 1 1 = ρ * (2 * θ - 1) := by
    have hsum : discM4 d2q16Nodes f3 0 0 1 1 = ∑ i : Fin 16,
        MvPolynomial.eval (d2q16Nodes i).ofLp (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) *
          f3 i := by
      rw [discM4_def]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [map_mul, map_pow, MvPolynomial.eval_X]; ring
    have hP2 : ∀ c : Fin 2,
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * MvPolynomial.X 1 ^ 2).degreeOf c ≤ 4 :=
      fun c ↦ (MvPolynomial.degreeOf_mul_le c _ _).trans
        (by have := hXdeg 0 2 c; have := hXdeg 1 2 c; omega)
    rw [hsum, heval_poly _ (hP2 0) (hP2 1), hx22, hI_add, hI_add, hI_add, hH4, hH2 0, hH2 1,
      hH0]; ring
  have hm2_00 : discM2 d2q16Nodes f3 0 0 = ρ * θ := by
    have hlhs : discM2 d2q16Nodes f3 0 0 = ∑ i : Fin 16, (∏ j : Fin 2, d2q16Nodes i (![0, 0] j)) *
        gradHermiteExpansion 3 a 1 (d2q16Weights i) (d2q16Nodes i) := by
      rw [discM2_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.prod_univ_two, f3]
    rw [hlhs, d2q16_gradHermite_moment_exact le_rfl (by omega)
      (restEqMoments_isSymmetric 2 ρ θ 3) ![0, 0], restEqMoments_two 2 ρ hθ]; simp
  have hdiff4 : restEqMoments 2 ρ θ 4 ![0, 0, 0, 0] - discM4 d2q16Nodes f3 0 0 0 0 =
      3 * ρ * (θ - 1) ^ 2 := by
    rw [restEqMoments_four 2 ρ hθ, hm4_0000]; simp only [↓reduceIte]; ring
  have hg3_00 : discM2 d2q16Nodes g3 0 0 = ρ * (Cᵥ + 1) * θ ^ 2 - 2 * ρ * (θ - 1) ^ 2 := by
    rw [show g3 = directParamGEq .totalEnergy 2 16 1 Cᵥ θ d2q16Nodes f3 from rfl,
      discM2_directParamGEq_totalEnergy, hm2_00, Fin.sum_univ_two, hm4_0000, hm4_0011,
      specificNonTransEnergy_def]; ring
  refine ⟨hm4_0000, hdiff4, hg3_00, fun hρ hθ1 ↦ ⟨?_, ?_⟩⟩
  · have hne : restEqMoments 2 ρ θ 4 ![0, 0, 0, 0] - discM4 d2q16Nodes f3 0 0 0 0 ≠ 0 := by
      rw [hdiff4]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hρ) (pow_ne_zero 2 (sub_ne_zero.mpr hθ1))
    exact (sub_ne_zero.mp hne).symm
  · have hne : 2 * ρ * (θ - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hρ) (pow_ne_zero 2 (sub_ne_zero.mpr hθ1))
    rw [hg3_00]; intro heq; apply hne; linarith

/-- **Degree-8 breakdown of 4-point quadrature vs. 5-point exactness (`_main.tex:2737-2739`)**:
`(He_4)^2` has degree `8`, so 4-point 1D quadrature and D2Q16 evaluate `He_4^2` to `0 ≠ 24`,
whereas 5-point 1D quadrature and D2Q25 integrate `He_4^2` exactly. -/
theorem hermite4_sq_quadrature_four_vs_five :
    Quadrature.gaussHermiteEval 4 (fun x ↦ ((TauCeti.hermiteℝ 4).eval x) ^ 2) = 0 ∧
    (∫ x : ℝ, ((TauCeti.hermiteℝ 4).eval x) ^ 2 ∂(gaussianReal 0 1)) = 24 ∧
    Quadrature.gaussHermiteEval 4 (fun x ↦ ((TauCeti.hermiteℝ 4).eval x) ^ 2) ≠
      (∫ x : ℝ, ((TauCeti.hermiteℝ 4).eval x) ^ 2 ∂(gaussianReal 0 1)) ∧
    Quadrature.gaussHermiteEval 5 (fun x ↦ ((TauCeti.hermiteℝ 4).eval x) ^ 2) =
      (∫ x : ℝ, ((TauCeti.hermiteℝ 4).eval x) ^ 2 ∂(gaussianReal 0 1)) ∧
    ∑ i : Fin 16, d2q16Weights i * ((TauCeti.hermiteℝ 4).eval (d2q16Nodes i 0)) ^ 2 = 0 ∧
    ∑ i : Fin 25, d2q25Weights i * ((TauCeti.hermiteℝ 4).eval (d2q25Nodes i 0)) ^ 2 =
      ∫ y : Fin 2 → ℝ, ((TauCeti.hermiteℝ 4).eval (y 0)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  obtain ⟨hz4, hint4, -⟩ := Quadrature.gaussHermiteEval_hermiteℝ_sq_lt_integral 4
  have hint24 : (∫ x : ℝ, ((TauCeti.hermiteℝ 4).eval x) ^ 2 ∂(gaussianReal 0 1)) = 24 := by
    rw [hint4]; norm_num [Nat.factorial]
  have h5 : Quadrature.gaussHermiteEval 5 (fun x ↦ ((TauCeti.hermiteℝ 4).eval x) ^ 2) =
      ∫ x : ℝ, ((TauCeti.hermiteℝ 4).eval x) ^ 2 ∂(gaussianReal 0 1) := by
    have hq_deg : (TauCeti.hermiteℝ 4 ^ 2).natDegree ≤ 2 * 5 - 1 :=
      (Polynomial.natDegree_pow_le).trans (by rw [Quadrature.natDegree_hermiteℝ_eq]; decide)
    simpa only [Polynomial.eval_pow] using
      Quadrature.gaussHermiteEval_poly_eq_integral (by decide : 1 ≤ 5) hq_deg
  have hd16 :
      ∑ i : Fin 16, d2q16Weights i * ((TauCeti.hermiteℝ 4).eval (d2q16Nodes i 0)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [d2q16Nodes_eq_gaussHermite]
      simp only [Matrix.cons_val_zero, Quadrature.eval_hermiteℝ_gaussHermiteNodes, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hd25 : ∑ i : Fin 25, d2q25Weights i * ((TauCeti.hermiteℝ 4).eval (d2q25Nodes i 0)) ^ 2 =
      ∫ y : Fin 2 → ℝ, ((TauCeti.hermiteℝ 4).eval (y 0)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    let B : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 ^ 4 - MvPolynomial.C 6 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C 3
    have hdeg_base : ∀ c : Fin 2, B.degreeOf c ≤ if c = 0 then 4 else 0 := fun c ↦
      (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ((MvPolynomial.degreeOf_sub_le _ _ _).trans
        (max_le ((MvPolynomial.degreeOf_pow_le _ _ _).trans
            (by rw [MvPolynomial.degreeOf_X]; split_ifs <;> decide))
          ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by
            rw [MvPolynomial.degreeOf_C, zero_add]
            exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
              (by rw [MvPolynomial.degreeOf_X]; split_ifs <;> decide)))))
        (by rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _))
    have hB : ∀ c : Fin 2, (B ^ 2).degreeOf c ≤ 9 := fun c ↦
      (MvPolynomial.degreeOf_pow_le c B 2).trans
        (by have := hdeg_base c; split_ifs at this <;> omega)
    have hev : ∀ y : Fin 2 → ℝ,
        MvPolynomial.eval y (B ^ 2) = ((TauCeti.hermiteℝ 4).eval (y 0)) ^ 2 :=
      fun y ↦ by rw [hermiteℝ_four_eval]; simp [B]
    simpa only [hev] using d2q25_mvPolynomial_exact (hB 0) (hB 1)
  exact ⟨hz4, hint24, Quadrature.gaussHermiteEval_hermiteℝ_sq_ne_integral 4, h5, hd16, hd25⟩

end Papers.arxiv_2510_04197
