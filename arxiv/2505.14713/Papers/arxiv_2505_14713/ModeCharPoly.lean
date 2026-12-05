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

public import Papers.arxiv_2505_14713.PdfModesSetup
public import Mathlib.Algebra.Polynomial.RuleOfSigns

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomial `p_1(z)` and Proof of `1 ≤ R ≤ 3`

This module formalizes the sixth-degree characteristic polynomial `p_1(z)` (Eq. 26), its exact
sign-equivalence with `deriv (kappaLogNormalPDFReal μ σ κ)` (Eq. 64), and the complete proof that
the positive real root count `R = p_1.roots.countP (0 < ·)` (counted with multiplicity) satisfies
`1 ≤ R ≤ 3`, refuting the literal "up to three modes" claim in Theorem 1 (L724) and ruling out
the `R = 5` case left open by Descartes' rule in Theorem 1 item 4 (L740–741) and Remark
`Number of Modes` (L757–760).

## Main declarations

* `kappaLogNormalCharPoly`: sixth-degree characteristic polynomial `p_1(z)` (Eq. 26).
* `deriv_kappaLogNormalPDFReal_eq_charPoly`: exact Eq. (64) derivative formula relating
  `deriv (kappaLogNormalPDFReal μ σ κ) x` and `p_1(x ^ κ)`.
* `charPoly_pos_roots_card_le_three`: unconditional upper bound `R ≤ 3` on positive roots of
  `p_1` (counted with multiplicity) for `σ > 0`, `κ > 0`.
* `charPoly_pos_roots_card_bounds`: combined lower and upper bounds `1 ≤ R ≤ 3`.
* `not_exists_three_localMax_kappaLogNormalPDFReal`: non-existence of three distinct positive
  local maxima of `kappaLogNormalPDFReal μ σ κ`.
* `card_localMax_kappaLogNormalPDFReal_Ioi_le_two`: finite-set cardinality bound `≤ 2` on
  positive local maxima of `kappaLogNormalPDFReal μ σ κ`.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Theorem 1 (`\label{theorem:peaks}`, Eq. 26, L722–745), Remark `Number of Modes` (L757–760),
  and Appendix A (`\label{app:modes}`, Eq. 64, L1911–1933).

## Formalization notes

* Theorem 1 (`\label{theorem:peaks}`, L724) literally states *"For `κ > 0` the PDF can sustain up
  to three modes"*. Because `p_1` admits at most `3` positive roots
  (`charPoly_pos_roots_card_le_three`) and three distinct positive local maxima would force two
  intervening positive local minima and hence `5` distinct positive roots of `p_1`,
  `kappaLogNormalPDFReal μ σ κ` admits at most `2` positive local maxima
  (`not_exists_three_localMax_kappaLogNormalPDFReal`,
  `card_localMax_kappaLogNormalPDFReal_Ioi_le_two`).
* Note: Theorem 1 item 4 (L740–741) and Remark `Number of Modes` (L757–760) accurately observe that
  Descartes' rule does not exclude `R = 5` when `a, b, c > 0` and that numerical search found no
  five-root parameter vector; `charPoly_pos_roots_card_le_three` settles that question
  unconditionally (`R ≤ 3`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. Characteristic Polynomial `p_1(z)` and Eq. (64) Sign Equivalences -/

private lemma mul_pos_iff_neg_l {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg ha h⟩

private lemma mul_neg_iff_neg_l {a b : ℝ} (ha : a < 0) : a * b < 0 ↔ 0 < b :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos ha h⟩

/-- Sixth-degree characteristic polynomial
`p_1(z) = z^6 - a z^5 + b z^4 - 2a z^3 + c z^2 - a z - 1` (Eq. 26). -/
def kappaLogNormalCharPoly (μ σ κ : ℝ) : Polynomial ℝ :=
  X ^ 6 - C (2 * μ * κ) * X ^ 5 + C (1 - 4 * κ * σ ^ 2 * (κ - 1)) * X ^ 4 -
    C (2 * (2 * μ * κ)) * X ^ 3 + C (4 * κ * σ ^ 2 * (κ + 1) - 1) * X ^ 2 -
    C (2 * μ * κ) * X - 1

/-- Definitional unfolding of `kappaLogNormalCharPoly`. -/
theorem kappaLogNormalCharPoly_def (μ σ κ : ℝ) :
    kappaLogNormalCharPoly μ σ κ =
      X ^ 6 - C (2 * μ * κ) * X ^ 5 + C (1 - 4 * κ * σ ^ 2 * (κ - 1)) * X ^ 4 -
        C (2 * (2 * μ * κ)) * X ^ 3 + C (4 * κ * σ ^ 2 * (κ + 1) - 1) * X ^ 2 -
        C (2 * μ * κ) * X - 1 := by rfl

/-- Evaluation of `kappaLogNormalCharPoly` at `z : ℝ`. -/
@[simp] theorem kappaLogNormalCharPoly_eval (μ σ κ z : ℝ) :
    (kappaLogNormalCharPoly μ σ κ).eval z =
      z ^ 6 - (2 * μ * κ) * z ^ 5 + (1 - 4 * κ * σ ^ 2 * (κ - 1)) * z ^ 4 -
        (2 * (2 * μ * κ)) * z ^ 3 + (4 * κ * σ ^ 2 * (κ + 1) - 1) * z ^ 2 -
        (2 * μ * κ) * z - 1 := by rw [kappaLogNormalCharPoly_def]; simp

/-- `kappaLogNormalCharPoly μ σ κ` has natural degree `6`. -/
@[simp] theorem kappaLogNormalCharPoly_natDegree (μ σ κ : ℝ) :
    (kappaLogNormalCharPoly μ σ κ).natDegree = 6 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [kappaLogNormalCharPoly_def]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_one, ite_eq_right (by omega : ¬ k = 6), ite_eq_right (by omega : ¬ k = 5),
      ite_eq_right (by omega : ¬ k = 4), ite_eq_right (by omega : ¬ k = 3),
      ite_eq_right (by omega : ¬ k = 2), ite_eq_right (by omega : ¬ 1 = k),
      ite_eq_right (by omega : ¬ k = 0)]; ring
  · rw [kappaLogNormalCharPoly_def]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

/-- `kappaLogNormalCharPoly μ σ κ` is monic. -/
theorem kappaLogNormalCharPoly_monic (μ σ κ : ℝ) : (kappaLogNormalCharPoly μ σ κ).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, kappaLogNormalCharPoly_natDegree,
    kappaLogNormalCharPoly_def]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num

/-- `kappaLogNormalCharPoly μ σ κ` is nonzero. -/
theorem kappaLogNormalCharPoly_ne_zero (μ σ κ : ℝ) : kappaLogNormalCharPoly μ σ κ ≠ 0 :=
  (kappaLogNormalCharPoly_monic μ σ κ).ne_zero

/-- At `z = 0`, `p_1(0) = -1`. -/
theorem kappaLogNormalCharPoly_eval_zero (μ σ κ : ℝ) :
    (kappaLogNormalCharPoly μ σ κ).eval 0 = -1 := by simp

/-- Exact Eq. (64) derivative formula for `κ > 0, σ > 0, x > 0`. -/
theorem deriv_kappaLogNormalPDFReal_eq_charPoly (μ : ℝ) {σ κ x : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hx : 0 < x) :
    deriv (kappaLogNormalPDFReal μ σ κ) x =
      (-1 / (8 * √(2 * Real.pi) * σ ^ 3 * κ * x ^ 2)) *
        Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) * x ^ (-3 * κ) *
        (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ) := by
  have hz : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  have hxm : x ^ (-3 * κ) = ((x ^ κ) ^ 3)⁻¹ := by
    rw [show (-3 * κ) = -(κ * ((3 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hx.le, Real.rpow_mul hx.le, Real.rpow_natCast]
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ κ hx, deriv_kappaLogNormalPDF_f1 μ σ κ hx,
    deriv_kappaLogNormalPDF_f2 κ hx, kappaLogNormalPDF_f1_def, kappaLogNormalPDF_f2_def,
    Real.kappaLog_of_ne_zero hκ.ne', kappaLogNormalCharPoly_eval]
  change _ = _ * _ * x ^ (-3 * κ) * _
  simp only [hxm, Real.rpow_sub hx, Real.rpow_neg hx.le, Real.rpow_one]
  field_simp [hσ.ne', hκ.ne', hx.ne', hz.ne']; ring

private lemma charPoly_pref_neg (μ : ℝ) {σ κ x : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hx : 0 < x) :
    (-1 / (8 * √(2 * Real.pi) * σ ^ 3 * κ * x ^ 2)) *
      Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) * x ^ (-3 * κ) < 0 :=
  mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (Real.exp_pos _))
    (Real.rpow_pos_of_pos hx _)

/-- Derivative-root equivalence (Eq. 64): `f'_X(x) = 0 ↔ p_1(x ^ κ) = 0`. -/
theorem hasDerivAt_kappaLogNormalPDFReal_eq_zero_iff_charPoly_eval (μ : ℝ) {σ κ x : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hx : 0 < x) :
    deriv (kappaLogNormalPDFReal μ σ κ) x = 0 ↔
      (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ) = 0 := by
  rw [deriv_kappaLogNormalPDFReal_eq_charPoly μ hσ hκ hx, mul_eq_zero,
    or_iff_right (charPoly_pref_neg μ hσ hκ hx).ne]

/-- Sign equivalence: `0 < f'_X(x) ↔ p_1(x ^ κ) < 0` for `κ > 0, σ > 0, x > 0`. -/
theorem deriv_kappaLogNormalPDFReal_pos_iff_charPoly_eval_neg (μ : ℝ) {σ κ x : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hx : 0 < x) :
    0 < deriv (kappaLogNormalPDFReal μ σ κ) x ↔
      (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ) < 0 := by
  rw [deriv_kappaLogNormalPDFReal_eq_charPoly μ hσ hκ hx]
  exact mul_pos_iff_neg_l (charPoly_pref_neg μ hσ hκ hx)

/-- Sign equivalence: `f'_X(x) < 0 ↔ 0 < p_1(x ^ κ)` for `κ > 0, σ > 0, x > 0`. -/
theorem deriv_kappaLogNormalPDFReal_neg_iff_charPoly_eval_pos (μ : ℝ) {σ κ x : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hx : 0 < x) :
    deriv (kappaLogNormalPDFReal μ σ κ) x < 0 ↔
      0 < (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ) := by
  rw [deriv_kappaLogNormalPDFReal_eq_charPoly μ hσ hκ hx]
  exact mul_neg_iff_neg_l (charPoly_pref_neg μ hσ hκ hx)

/-- Strict monotonicity of `kappaLogNormalPDFReal` on a convex subset of `(0, ∞)` where
`p_1(x ^ κ) < 0` on the interior. -/
theorem strictMonoOn_kappaLogNormalPDFReal_of_charPoly_neg {μ σ κ : ℝ} {s : Set ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hc : Convex ℝ s) (hs : ∀ x ∈ s, 0 < x)
    (hp : ∀ x ∈ interior s, (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ) < 0) :
    StrictMonoOn (kappaLogNormalPDFReal μ σ κ) s :=
  strictMonoOn_kappaLogNormalPDFReal_of_deriv_pos hc hs fun x hx ↦
    (deriv_kappaLogNormalPDFReal_pos_iff_charPoly_eval_neg μ hσ hκ
      (hs x (interior_subset hx))).mpr (hp x hx)

/-- Strict antitonicity of `kappaLogNormalPDFReal` on a convex subset of `(0, ∞)` where
`0 < p_1(x ^ κ)` on the interior. -/
theorem strictAntiOn_kappaLogNormalPDFReal_of_charPoly_pos {μ σ κ : ℝ} {s : Set ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hc : Convex ℝ s) (hs : ∀ x ∈ s, 0 < x)
    (hp : ∀ x ∈ interior s, 0 < (kappaLogNormalCharPoly μ σ κ).eval (x ^ κ)) :
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) s :=
  strictAntiOn_kappaLogNormalPDFReal_of_deriv_neg hc hs fun x hx ↦
    (deriv_kappaLogNormalPDFReal_neg_iff_charPoly_eval_pos μ hσ hκ
      (hs x (interior_subset hx))).mpr (hp x hx)

/-- `p_1(z) → +∞` as `z → +∞`. -/
theorem tendsto_kappaLogNormalCharPoly_atTop (μ σ κ : ℝ) :
    Tendsto (fun z ↦ (kappaLogNormalCharPoly μ σ κ).eval z) atTop atTop :=
  Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := kappaLogNormalCharPoly μ σ κ) (by
    rw [Polynomial.degree_eq_natDegree (kappaLogNormalCharPoly_ne_zero μ σ κ),
      kappaLogNormalCharPoly_natDegree]; decide)
    ((kappaLogNormalCharPoly_monic μ σ κ).leadingCoeff ▸ zero_le_one)

/-! ### 2. Lower and Upper Bounds on Positive Roots: `1 ≤ R ≤ 3` -/

/-- `p_1(z)` always has at least one positive root (`1 ≤ p_1.roots.countP (0 < ·)`). -/
theorem charPoly_pos_roots_card_ge_one (μ σ κ : ℝ) :
    1 ≤ (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) := by
  set p := kappaLogNormalCharPoly μ σ κ
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp ((tendsto_kappaLogNormalCharPoly_atTop μ σ κ).eventually_gt_atTop 0)
  obtain ⟨z, hz, hze⟩ := intermediate_value_Ioo
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 M)).le p.continuousOn
    ⟨by rw [kappaLogNormalCharPoly_eval_zero]; norm_num, hM (max 1 M) (le_max_right 1 M)⟩
  exact Nat.succ_le_iff.mpr (Multiset.countP_pos.mpr
    ⟨z, (Polynomial.mem_roots (kappaLogNormalCharPoly_ne_zero μ σ κ)).mpr hze, hz.1⟩)

private lemma poly_eq_of_eval_eq {p q : ℝ[X]} (h : ∀ z : ℝ, p.eval z = q.eval z) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (Set.infinite_univ.mono fun z _ ↦ h z)

private noncomputable def charQuotNumer (b c : ℝ) : Polynomial ℝ :=
  X ^ 6 + C b * X ^ 4 + C c * X ^ 2 - 1

private noncomputable def charQuotDenom : Polynomial ℝ := X * (X ^ 2 + 1) ^ 2

private noncomputable def charQuotDerivPoly (b c : ℝ) : Polynomial ℝ :=
  X ^ 4 + C (5 - b) * X ^ 3 + C (3 * (b - c)) * X ^ 2 + C (c + 5) * X + 1

private lemma charQuotDerivPoly_natDegree (b c : ℝ) : (charQuotDerivPoly b c).natDegree = 4 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [charQuotDerivPoly]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one,
      ite_eq_right (by omega : ¬ k = 4), ite_eq_right (by omega : ¬ k = 3),
      ite_eq_right (by omega : ¬ k = 2), ite_eq_right (by omega : ¬ 1 = k),
      ite_eq_right (by omega : ¬ k = 0)]; ring
  · rw [charQuotDerivPoly]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    norm_num

private lemma charQuotDerivPoly_ne_zero (b c : ℝ) : charQuotDerivPoly b c ≠ 0 := fun h ↦ by
  have := congrArg (eval 0) h; simp [charQuotDerivPoly] at this

private lemma charQuotDerivPoly_signVariations_le_two {b c : ℝ} (hc : 0 < c + 5) :
    (charQuotDerivPoly b c).signVariations ≤ 2 := by
  have hlist : (charQuotDerivPoly b c).coeffList = [1, 5 - b, 3 * (b - c), c + 5, 1] := by
    rw [Polynomial.coeffList_of_ne_zero (charQuotDerivPoly_ne_zero b c),
      charQuotDerivPoly_natDegree, show (List.range (4 + 1)).reverse = [4, 3, 2, 1, 0] from rfl]
    simp only [List.map_cons, List.map_nil, charQuotDerivPoly, coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_one]; norm_num
  rw [Polynomial.signVariations, hlist, ← List.signVariations_map_sign]
  simp only [List.map_cons, List.map_nil, sign_one, sign_pos hc]
  cases SignType.sign (5 - b) <;> cases SignType.sign (3 * (b - c)) <;> decide

private lemma charPoly_eq_charQuotNumer_sub (μ σ κ : ℝ) :
    kappaLogNormalCharPoly μ σ κ =
      charQuotNumer (1 - 4 * κ * σ ^ 2 * (κ - 1)) (4 * κ * σ ^ 2 * (κ + 1) - 1) -
        C (2 * μ * κ) * charQuotDenom :=
  poly_eq_of_eval_eq fun _ ↦ by simp [charQuotNumer, charQuotDenom]; ring

private lemma charQuotNumer_deriv_identity (b c : ℝ) :
    (charQuotNumer b c).derivative * charQuotDenom -
        (charQuotNumer b c) * charQuotDenom.derivative =
      (X ^ 2 + 1) * (charQuotDerivPoly b c).comp (X ^ 2) :=
  poly_eq_of_eval_eq fun _ ↦ by
    rw [charQuotNumer, charQuotDenom, charQuotDerivPoly]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_X,
      derivative_one, derivative_C, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_one, eval_zero, eval_comp]; ring

private lemma charPoly_deriv_identity (μ σ κ : ℝ) :
    (kappaLogNormalCharPoly μ σ κ).derivative * charQuotDenom -
        (kappaLogNormalCharPoly μ σ κ) * charQuotDenom.derivative =
      (X ^ 2 + 1) * (charQuotDerivPoly (1 - 4 * κ * σ ^ 2 * (κ - 1))
        (4 * κ * σ ^ 2 * (κ + 1) - 1)).comp (X ^ 2) := by
  rw [charPoly_eq_charQuotNumer_sub]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
  have hlin : ∀ A B C D E : ℝ[X], (A - E * B) * D - (C - E * D) * B = A * D - C * B :=
    fun _ _ _ _ _ ↦ by ring
  rw [hlin, charQuotNumer_deriv_identity]

private lemma rootMultiplicity_comp_X_sq {D : ℝ[X]} (hD : D ≠ 0) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    (D.comp (X ^ 2)).rootMultiplicity z₀ = D.rootMultiplicity (z₀ ^ 2) := by
  obtain ⟨R, hfact, hndvd⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD (z₀ ^ 2)
  have hR : R.eval (z₀ ^ 2) ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hndvd
  have hcomp : D.comp (X ^ 2) = (X - C z₀) ^ (D.rootMultiplicity (z₀ ^ 2)) *
      ((X + C z₀) ^ (D.rootMultiplicity (z₀ ^ 2)) * R.comp (X ^ 2)) := by
    conv_lhs => rw [hfact]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, show X ^ 2 - C (z₀ ^ 2) = (X - C z₀) * (X + C z₀) by rw [C_pow]; ring,
      mul_pow, mul_assoc]
  have hne : D.comp (X ^ 2) ≠ 0 := fun h0 ↦ by
    rw [hcomp, mul_eq_zero] at h0; rcases h0 with h0 | h0
    · exact pow_ne_zero _ (X_sub_C_ne_zero z₀) h0
    · have h0' := congrArg (eval z₀) h0
      simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_comp, eval_zero] at h0'
      exact hR (by simpa using (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ (by linarith)))
  rw [hcomp] at hne ⊢
  have hm1 : ((X + C z₀) ^ D.rootMultiplicity (z₀ ^ 2)).rootMultiplicity z₀ = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by
      rw [IsRoot, eval_pow, eval_add, eval_X, eval_C]; exact pow_ne_zero _ (by linarith))
  have hm2 : (R.comp (X ^ 2)).rootMultiplicity z₀ = 0 := Polynomial.rootMultiplicity_eq_zero
    (by simp only [IsRoot.def, eval_comp, eval_pow, eval_X]; exact hR)
  rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_mul (right_ne_zero_of_mul hne), hm1, hm2, add_zero, add_zero]

private lemma charPoly_rootMultiplicity_sub_one_le (μ σ κ : ℝ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    (kappaLogNormalCharPoly μ σ κ).rootMultiplicity z₀ - 1 ≤
      (charQuotDerivPoly (1 - 4 * κ * σ ^ 2 * (κ - 1))
        (4 * κ * σ ^ 2 * (κ + 1) - 1)).rootMultiplicity (z₀ ^ 2) := by
  set p := kappaLogNormalCharPoly μ σ κ
  set D := charQuotDerivPoly (1 - 4 * κ * σ ^ 2 * (κ - 1)) (4 * κ * σ ^ 2 * (κ + 1) - 1)
  have hdvd : (X - C z₀) ^ (p.rootMultiplicity z₀ - 1) ∣ (X ^ 2 + 1) * D.comp (X ^ 2) := by
    rw [← charPoly_deriv_identity]
    exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow (X - C z₀)
      (p.rootMultiplicity_sub_one_le_derivative_rootMultiplicity z₀)).trans
      (p.derivative.pow_rootMultiplicity_dvd z₀)) _) (dvd_mul_of_dvd_left ((pow_dvd_pow (X - C z₀)
      (Nat.sub_le (p.rootMultiplicity z₀) 1)).trans (p.pow_rootMultiplicity_dvd z₀)) _)
  have hmul : (X ^ 2 + 1) * D.comp (X ^ 2) ≠ 0 := mul_ne_zero
    (fun h0 ↦ by simpa using congrArg (eval 0) h0) fun h0 ↦ by
      have hd := congrArg Polynomial.natDegree h0
      rw [natDegree_comp, charQuotDerivPoly_natDegree, natDegree_X_pow] at hd; norm_num at hd
  have hm0 : (X ^ 2 + 1 : ℝ[X]).rootMultiplicity z₀ = 0 := Polynomial.rootMultiplicity_eq_zero
    (by simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; positivity)
  have hm_mul := (Polynomial.le_rootMultiplicity_iff hmul).mpr hdvd
  rwa [Polynomial.rootMultiplicity_mul hmul, hm0, zero_add,
    rootMultiplicity_comp_X_sq (charQuotDerivPoly_ne_zero _ _) hz₀] at hm_mul

private lemma countP_pos_eq_sum (s : Multiset ℝ) :
    s.countP (0 < ·) = ∑ x ∈ s.toFinset.filter (0 < ·), s.count x := by
  classical
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq (s.filter (0 < ·)),
    show (s.filter (0 < ·)).toFinset = s.toFinset.filter (0 < ·) from Finset.ext fun z ↦ by simp]
  exact Finset.sum_congr rfl fun z hz ↦ Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2

/-- **Refutation of `R = 5` (Theorem 1 item 4)**: for all `κ > 0, σ > 0, μ : ℝ`,
`(kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) ≤ 3`. -/
theorem charPoly_pos_roots_card_le_three (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) ≤ 3 := by
  classical
  set p := kappaLogNormalCharPoly μ σ κ; set a := 2 * μ * κ
  set b := 1 - 4 * κ * σ ^ 2 * (κ - 1); set c := 4 * κ * σ ^ 2 * (κ + 1) - 1
  set D := charQuotDerivPoly b c; set s := p.roots.toFinset.filter (0 < ·)
  set t := D.roots.toFinset.filter (0 < ·); set s2 := s.image (fun z ↦ z ^ 2)
  have hD_ne : D ≠ 0 := charQuotDerivPoly_ne_zero b c
  have hp_ne : p ≠ 0 := kappaLogNormalCharPoly_ne_zero μ σ κ
  have hinj : Set.InjOn (fun z : ℝ ↦ z ^ 2) s := fun x hx y hy hxy ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, s] at hx hy
    exact (sq_eq_sq₀ hx.2.le hy.2.le).mp hxy
  have hinter : s2.card ≤ (t \ s2).card + 1 := by
    refine Finset.card_le_sdiff_of_interleaved fun u hu v hv huv _ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, s] at hx hy
    have hxy : x < y := by nlinarith [hx.2, hy.2]
    let φ : ℝ → ℝ := fun z ↦ (charQuotNumer b c).eval z / charQuotDenom.eval z
    have hQpos : ∀ z ∈ Set.Icc x y, 0 < charQuotDenom.eval z := fun z hz ↦ by
      have := hx.2.trans_le hz.1
      simp only [charQuotDenom, eval_mul, eval_X, eval_pow, eval_add, eval_one]; positivity
    have hφeq : ∀ {z}, z ∈ Set.Icc x y → p.eval z = 0 → φ z = a := fun {z} hz hp0 ↦ by
      dsimp [p] at hp0; rw [charPoly_eq_charQuotNumer_sub] at hp0
      simp only [eval_sub, eval_mul, eval_C, sub_eq_zero] at hp0
      exact (div_eq_iff (hQpos z hz).ne').mpr hp0
    have hφder : ∀ z ∈ Set.Ioo x y, HasDerivAt φ
        (((z ^ 2 + 1) * D.eval (z ^ 2)) / (charQuotDenom.eval z) ^ 2) z := fun z hz ↦
      (((charQuotNumer b c).hasDerivAt z).div (charQuotDenom.hasDerivAt z)
        (hQpos z (Ioo_subset_Icc_self hz)).ne').congr_deriv <| by
        simpa only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_comp] using
          congrArg (· / (charQuotDenom.eval z) ^ 2)
            (congrArg (eval z) (charQuotNumer_deriv_identity b c))
    obtain ⟨w, hw, hwder⟩ := exists_hasDerivAt_eq_zero hxy (ContinuousOn.div
      (charQuotNumer b c).continuousOn charQuotDenom.continuousOn fun z hz ↦ (hQpos z hz).ne')
      ((hφeq (left_mem_Icc.mpr hxy.le) hx.1).trans (hφeq (right_mem_Icc.mpr hxy.le) hy.1).symm)
      hφder
    have hDz : D.eval (w ^ 2) = 0 := (div_eq_zero_iff.mp hwder).elim
      (fun hnum ↦ (mul_eq_zero.mp hnum).resolve_left (by positivity))
      fun hden ↦ absurd (eq_zero_of_pow_eq_zero hden) (hQpos w (Ioo_subset_Icc_self hw)).ne'
    refine ⟨w ^ 2, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hD_ne).mpr hDz),
      sq_pos_of_pos (hx.2.trans hw.1)⟩, (sq_lt_sq₀ hx.2.le (hx.2.trans hw.1).le).mpr hw.1,
      (sq_lt_sq₀ (hx.2.trans hw.1).le ((hx.2.trans hw.1).trans hw.2).le).mpr hw.2⟩
  have hle_D : p.roots.countP (0 < ·) ≤ D.roots.countP (0 < ·) + 1 := by
    calc p.roots.countP (0 < ·)
        = (∑ z ∈ s, (p.rootMultiplicity z - 1)) + s.card := by
          rw [countP_pos_eq_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z hz ↦ ?_; rw [Polynomial.count_roots]
          exact (tsub_add_cancel_of_le <| Nat.succ_le_iff.mpr <| (Polynomial.rootMultiplicity_pos
            hp_ne).mpr <| isRoot_of_mem_roots (Multiset.mem_toFinset.mp
            (Finset.mem_filter.mp hz).1)).symm
      _ ≤ (∑ u ∈ s2, D.roots.count u) + ((∑ u ∈ t \ s2, D.roots.count u) + 1) := by
          refine add_le_add ?_ ((Finset.card_image_of_injOn hinj).symm.trans_le (hinter.trans ?_))
          · rw [Finset.sum_image (fun _ hx _ hy hxy ↦ hinj hx hy hxy)]
            refine Finset.sum_le_sum fun z hz ↦ ?_; rw [Polynomial.count_roots]
            exact charPoly_rootMultiplicity_sub_one_le μ σ κ (Finset.mem_filter.mp hz).2
          · rw [Finset.card_eq_sum_ones]
            refine Nat.add_le_add_right (Finset.sum_le_sum fun u hu ↦ ?_) 1
            exact Nat.succ_le_iff.mpr <| Multiset.count_pos.mpr <|
              Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
      _ = D.roots.countP (0 < ·) + 1 := by
          dsimp only [t]; rw [← add_assoc, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_self_eq_union, countP_pos_eq_sum D.roots]; congr 1
          refine (Finset.sum_subset Finset.subset_union_right fun u hu hut ↦ ?_).symm
          have hu_pos : 0 < u := (Finset.mem_union.mp hu).elim (fun hs2 ↦ by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs2
            exact sq_pos_of_pos (Finset.mem_filter.mp hz).2) fun ht ↦ (Finset.mem_filter.mp ht).2
          exact Multiset.count_eq_zero.mpr fun hur ↦
            hut (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hur, hu_pos⟩)
  have hc5 : 0 < c + 5 := by dsimp [c]; nlinarith [mul_pos hκ (sq_pos_of_pos hσ)]
  exact hle_D.trans (Nat.add_le_add_right
    (D.roots_countP_pos_le_signVariations.trans (charQuotDerivPoly_signVariations_le_two hc5)) 1)

/-- **Main positive-root count theorem**: for all `κ > 0, σ > 0, μ : ℝ`, `1 ≤ R ≤ 3`. -/
theorem charPoly_pos_roots_card_bounds (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    1 ≤ (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) ∧
      (kappaLogNormalCharPoly μ σ κ).roots.countP (0 < ·) ≤ 3 :=
  ⟨charPoly_pos_roots_card_ge_one μ σ κ, charPoly_pos_roots_card_le_three μ hσ hκ⟩

private lemma exists_isLocalMin_Ioo_of_isLocalMax (μ : ℝ) {σ κ a b : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (ha : 0 < a) (hab : a < b)
    (hma : IsLocalMax (kappaLogNormalPDFReal μ σ κ) a)
    (hmb : IsLocalMax (kappaLogNormalPDFReal μ σ κ) b) :
    ∃ m ∈ Set.Ioo a b, IsLocalMin (kappaLogNormalPDFReal μ σ κ) m := by
  let f := kappaLogNormalPDFReal μ σ κ
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_kappaLogNormalPDFReal μ σ κ (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hcont
  have hinf_contra : ∀ {u v : ℝ}, 0 < u → u < v →
      (∀ y ∈ Set.Ioo u v, deriv f y = 0) → False := fun {u v} hu huv hder ↦ by
    have hinj : Set.InjOn (fun y : ℝ ↦ y ^ κ) (Set.Ioo u v) := fun x hx y hy hxy ↦
      le_antisymm
        (not_lt.mp fun h ↦ absurd hxy (Real.rpow_lt_rpow (hu.trans hy.1).le h hκ).ne')
        (not_lt.mp fun h ↦ absurd hxy.symm (Real.rpow_lt_rpow (hu.trans hx.1).le h hκ).ne')
    have hsub : (fun y : ℝ ↦ y ^ κ) '' Set.Ioo u v ⊆
        ((kappaLogNormalCharPoly μ σ κ).roots.toFinset : Set ℝ) := by
      rintro z ⟨y, hy, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (kappaLogNormalCharPoly_ne_zero μ σ κ), Polynomial.IsRoot.def]
      exact (hasDerivAt_kappaLogNormalPDFReal_eq_zero_iff_charPoly_eval μ hσ hκ
        (hu.trans hy.1)).mp (hder y hy)
    exact (((Set.Ioo_infinite huv).image hinj).mono hsub) (Finset.finite_toSet _)
  have hma_ne : m ≠ a := by
    intro hm_eq
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hma
    let c := min b (a + δ)
    have hac : a < c := lt_min hab (lt_add_of_pos_right a hδ)
    have hcb : c ≤ b := min_le_left _ _
    refine hinf_contra ha hac fun y hy ↦ ?_
    have hev : f =ᶠ[𝓝 y] fun _ ↦ f a := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      have ht_mem : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le.trans hcb⟩
      have ht_dist : dist t a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [ht.2, min_le_right b (a + δ)]
      exact le_antisymm (hball ht_dist) (hm_eq ▸ hm_min ht_mem)
    rw [hev.deriv_eq, deriv_const']
  have hmb_ne : m ≠ b := by
    intro hm_eq
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmb
    let c := max a (b - δ)
    have hcb : c < b := max_lt hab (sub_lt_self b hδ)
    have hac : a ≤ c := le_max_left _ _
    refine hinf_contra (ha.trans_le hac) hcb fun y hy ↦ ?_
    have hev : f =ᶠ[𝓝 y] fun _ ↦ f b := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      have ht_mem : t ∈ Set.Icc a b := ⟨hac.trans ht.1.le, ht.2.le⟩
      have ht_dist : dist t b < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
        linarith [ht.1, le_max_right a (b - δ)]
      exact le_antisymm (hball ht_dist) (hm_eq ▸ hm_min ht_mem)
    rw [hev.deriv_eq, deriv_const']
  have hm_oo : m ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hm_mem.1 hma_ne.symm, lt_of_le_of_ne hm_mem.2 hmb_ne⟩
  exact ⟨m, hm_oo, hm_min.isLocalMin (Icc_mem_nhds hm_oo.1 hm_oo.2)⟩

/-- **Refutation of Theorem 1 (`L724`) "up to three modes"**: for all `μ : ℝ`, `0 < σ`, `0 < κ`,
`kappaLogNormalPDFReal μ σ κ` cannot admit three distinct positive local maxima. -/
theorem not_exists_three_localMax_kappaLogNormalPDFReal (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) :
    ¬ ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₁ ∧
        IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₂ ∧
        IsLocalMax (kappaLogNormalPDFReal μ σ κ) x₃ := by
  rintro ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hm₁, hm₂, hm₃⟩
  obtain ⟨m₁, hm₁_oo, hm₁_min⟩ := exists_isLocalMin_Ioo_of_isLocalMax μ hσ hκ hx₁ hx₁₂ hm₁ hm₂
  obtain ⟨m₂, hm₂_oo, hm₂_min⟩ :=
    exists_isLocalMin_Ioo_of_isLocalMax μ hσ hκ (hx₁.trans hx₁₂) hx₂₃ hm₂ hm₃
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  have hx₃ : 0 < x₃ := hx₂.trans hx₂₃
  have hm₁_pos : 0 < m₁ := hx₁.trans hm₁_oo.1
  have hm₂_pos : 0 < m₂ := hx₂.trans hm₂_oo.1
  have hroot : ∀ {x : ℝ}, 0 < x → deriv (kappaLogNormalPDFReal μ σ κ) x = 0 →
      x ^ κ ∈ (kappaLogNormalCharPoly μ σ κ).roots := fun hx hder ↦
    (Polynomial.mem_roots (kappaLogNormalCharPoly_ne_zero μ σ κ)).mpr
      ((hasDerivAt_kappaLogNormalPDFReal_eq_zero_iff_charPoly_eval μ hσ hκ hx).mp hder)
  have hz1 : x₁ ^ κ < m₁ ^ κ := Real.rpow_lt_rpow hx₁.le hm₁_oo.1 hκ
  have hz2 : m₁ ^ κ < x₂ ^ κ := Real.rpow_lt_rpow hm₁_pos.le hm₁_oo.2 hκ
  have hz3 : x₂ ^ κ < m₂ ^ κ := Real.rpow_lt_rpow hx₂.le hm₂_oo.1 hκ
  have hz4 : m₂ ^ κ < x₃ ^ κ := Real.rpow_lt_rpow hm₂_pos.le hm₂_oo.2 hκ
  let p := kappaLogNormalCharPoly μ σ κ
  let S : Finset ℝ := {x₁ ^ κ, m₁ ^ κ, x₂ ^ κ, m₂ ^ κ, x₃ ^ κ}
  have hS_card : S.card = 5 := by
    have h1 : x₁ ^ κ ∉ ({m₁ ^ κ, x₂ ^ κ, m₂ ^ κ, x₃ ^ κ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h) <;> linarith
    have h2 : m₁ ^ κ ∉ ({x₂ ^ κ, m₂ ^ κ, x₃ ^ κ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> linarith
    have h3 : x₂ ^ κ ∉ ({m₂ ^ κ, x₃ ^ κ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith
    have h4 : m₂ ^ κ ∉ ({x₃ ^ κ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]; intro h; linarith
    simp [S, h1, h2, h3, h4]
  have hS_sub : S ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton, S] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hroot hx₁ hm₁.deriv_eq_zero, Real.rpow_pos_of_pos hx₁ κ⟩
    · exact ⟨hroot hm₁_pos hm₁_min.deriv_eq_zero, Real.rpow_pos_of_pos hm₁_pos κ⟩
    · exact ⟨hroot hx₂ hm₂.deriv_eq_zero, Real.rpow_pos_of_pos hx₂ κ⟩
    · exact ⟨hroot hm₂_pos hm₂_min.deriv_eq_zero, Real.rpow_pos_of_pos hm₂_pos κ⟩
    · exact ⟨hroot hx₃ hm₃.deriv_eq_zero, Real.rpow_pos_of_pos hx₃ κ⟩
  have hle : 5 ≤ p.roots.countP (0 < ·) := by
    rw [← hS_card, Multiset.countP_eq_card_filter]
    exact (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le _)
  have hle3 : p.roots.countP (0 < ·) ≤ 3 := charPoly_pos_roots_card_le_three μ hσ hκ
  omega

/-- Any finite set of positive local maxima of `kappaLogNormalPDFReal μ σ κ` has cardinality
at most `2` (refuting the literal "up to three modes" statement in Theorem 1, `L724`). -/
theorem card_localMax_kappaLogNormalPDFReal_Ioi_le_two (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 < x ∧ IsLocalMax (kappaLogNormalPDFReal μ σ κ) x) : S.card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ S.card := by omega
  let e := S.orderEmbOfFin rfl
  have hi0 := hS (e ⟨0, by omega⟩) (Finset.orderEmbOfFin_mem S rfl _)
  have hi1 := hS (e ⟨1, by omega⟩) (Finset.orderEmbOfFin_mem S rfl _)
  have hi2 := hS (e ⟨2, by omega⟩) (Finset.orderEmbOfFin_mem S rfl _)
  exact not_exists_three_localMax_kappaLogNormalPDFReal μ hσ hκ
    ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩, hi0.1,
      e.strictMono (Fin.mk_lt_mk.mpr (by decide)),
      e.strictMono (Fin.mk_lt_mk.mpr (by decide)), hi0.2, hi1.2, hi2.2⟩

end Papers.arxiv_2505_14713
