module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.GlobalAttractivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries

/-!
# Numerical Example 4.1: Analysis, Parameter Discrepancies, and Repaired Convergence

Formalization of Section 4, Example 4.1 (`\label{fig:modelacaox2}`, lines 724–805) of
`arXiv:2502.11016v1`:

1. Activation-function verification for `min (Real.arctan |u|) 1`, `Real.tanh u`,
   `u / Real.sqrt (1 + u ^ 2)`, and `1 / (1 + Real.exp (-u)) - 1 / 2`.
2. Formal disproofs of two parameter discrepancies in the literal statement of Example 4.1:
   - At `m = 0`, `a₂(0) = 1 / (0 + 1) = 1 ∉ (-1, 1)` (`ex41LiteralA_one_zero`), violating both
     the standing domain condition `|a_i(m)| < 1` and hypothesis `(H1)`.
   - For `g₁₁(u) = 1 / (1 + Real.exp (-u)) - 1 / 2`, the bound `|g₁₁(u)| ≤ 1 / 4` for `|u| > 1`
     fails at `u = 2` (`not_isH6Activation_actLogisticCentered_quarter`), while `(H6)` holds with
     `G₁₁ = 1 / 2` (`isH6Activation_actLogisticCentered_half`). Setting `G_{ij} = 1 / 2` globally
     without time-shifting `a₂` destroys the M-matrix property (`not_isMMatrix_unshifted_half`).
3. Repaired `3`-neuron, `2`-channel system `ex41System` (shifting `a₂` to `1 / (m + 2)` and setting
   `G₁₁ = 1 / 2`, `G_{ij} = 1 / 4` elsewhere): verification of `(H1)`–`(H6)`, proof that
   `ex41System.mHat ex41F ex41G` is a singular M-matrix (`ex41System_mHat_isSingularMMatrix`), and
   global convergence to `(0, 0, 0)` (`ex41System_tendsto_solution_zero`), together with asymptotic
   convergence for classical trajectories of the unshifted recurrence started at `σ ≥ 1`.

## Main declarations

* `actMinArctan`, `isH6Activation_actMinArctan`, `isH6Activation_tanh`,
  `actSqrtFrac`, `isH6Activation_actSqrtFrac`,
  `actLogisticCentered`, `isH6Activation_actLogisticCentered_half`,
  `isH6StarActivation_actLogisticCentered_quarter`,
  `not_isH6Activation_actLogisticCentered_quarter`
* `ex41LiteralA`, `ex41LiteralA_one_zero`, `ex41PaperMHat`, `ex41PaperMHat_isSingularMMatrix`,
  `not_isMMatrix_unshifted_half`
* `ex41System`, `ex41F`, `ex41G`, `ex41System_mHat_eq`, `ex41System_mHat_isSingularMMatrix`,
  `ex41System_tendsto_solution_zero`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 4, Example 4.1 (lines 724–805).

## Formalization Notes

Two parameter discrepancies in Example 4.1 (`arXiv:2502.11016v1`, lines 726 and 770) are recorded
in `README.md#formalization-notes` and proved here via `ex41LiteralA_one_zero`,
`not_isH6Activation_actLogisticCentered_quarter`, and `not_isMMatrix_unshifted_half`.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix Topology

section ActivationsAndSeries

/-- Activation function `u ↦ min (Real.arctan |u|) 1` from Example 4.1. -/
noncomputable def actMinArctan (u : ℝ) : ℝ := min (Real.arctan |u|) 1

/-- `actMinArctan` satisfies `(H6)` with constant `L = 1`. -/
theorem isH6Activation_actMinArctan : IsH6Activation actMinArctan 1 := by
  rw [isH6Activation_iff]
  have hcont : Continuous actMinArctan :=
    (Real.continuous_arctan.comp continuous_abs).min continuous_const
  refine ⟨hcont, zero_lt_one, fun u _ ↦ ?_, fun u _ hu0 ↦ ?_⟩
  · have hnonneg : 0 ≤ actMinArctan u :=
      le_min (Real.arctan_nonneg.mpr (abs_nonneg u)) zero_le_one
    rw [abs_of_nonneg hnonneg]
    exact min_le_right _ _
  · have hnonneg : 0 ≤ actMinArctan u :=
      le_min (Real.arctan_nonneg.mpr (abs_nonneg u)) zero_le_one
    rw [abs_of_nonneg hnonneg, one_mul]
    exact (min_le_left _ _).trans_lt (Real.arctan_lt_self (abs_pos.mpr hu0))

private lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have heq : Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [heq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  refine ((h1.sub h2).div_const 2).congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have heq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((hasDerivAt_sinh_real x).div
    (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa only [sq] using Real.cosh_sq_sub_sinh_sq x
  rw [hsq, one_div, inv_pow]

/-- `Real.tanh` satisfies `|Real.tanh u| < 1` for every `u : ℝ`. -/
theorem abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_lt_one (Real.cosh_pos u)]
  have hsq := Real.cosh_sq_sub_sinh_sq u
  nlinarith [sq_abs (Real.sinh u), abs_nonneg (Real.sinh u), Real.cosh_pos u]

/-- `Real.tanh` satisfies `(H6)` with constant `L = 1`. -/
theorem isH6Activation_tanh : IsH6Activation Real.tanh 1 := by
  rw [isH6Activation_iff]
  have hdiff : Differentiable ℝ Real.tanh := fun x ↦ (hasDerivAt_tanh_real x).differentiableAt
  refine ⟨hdiff.continuous, zero_lt_one, fun u _ ↦ (abs_tanh_lt_one u).le, fun u _ hu0 ↦ ?_⟩
  rw [one_mul]
  have hd_lt_one : ∀ c : ℝ, c ≠ 0 → (Real.cosh c)⁻¹ ^ 2 < 1 := fun c hc ↦ by
    have hsinh_ne : Real.sinh c ≠ 0 := fun h0 ↦ hc (Real.sinh_eq_zero.mp h0)
    have hsq := Real.cosh_sq_sub_sinh_sq c
    have hcosh_gt : 1 < Real.cosh c := by
      nlinarith [sq_pos_of_ne_zero hsinh_ne, Real.cosh_pos c]
    have hinv_lt : (Real.cosh c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcosh_gt
    nlinarith [inv_nonneg.mpr (Real.cosh_pos c).le]
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.tanh
      (fun x ↦ (Real.cosh x)⁻¹ ^ 2) hneg hdiff.continuous.continuousOn
      (fun x _ ↦ hasDerivAt_tanh_real x)
    have hslope : -Real.tanh u = (Real.cosh c)⁻¹ ^ 2 * (-u) := by
      rw [hderiv, Real.tanh_zero, zero_sub, zero_sub,
        div_mul_cancel₀ _ (neg_ne_zero.mpr hu0)]
    have hneg_u : 0 < -u := neg_pos.mpr hneg
    have hfu_neg : Real.tanh u < 0 := by
      have : 0 < -Real.tanh u := by rw [hslope]; exact mul_pos (by positivity) hneg_u
      linarith
    rw [abs_of_neg hfu_neg, abs_of_neg hneg, hslope]
    exact mul_lt_of_lt_one_left hneg_u (hd_lt_one c hc.2.ne)
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.tanh
      (fun x ↦ (Real.cosh x)⁻¹ ^ 2) hpos hdiff.continuous.continuousOn
      (fun x _ ↦ hasDerivAt_tanh_real x)
    have hslope : Real.tanh u = (Real.cosh c)⁻¹ ^ 2 * u := by
      rw [hderiv, Real.tanh_zero, sub_zero, sub_zero, div_mul_cancel₀ _ hu0]
    have hfu_pos : 0 < Real.tanh u := by rw [hslope]; exact mul_pos (by positivity) hpos
    rw [abs_of_pos hfu_pos, abs_of_pos hpos, hslope]
    exact mul_lt_of_lt_one_left hpos (hd_lt_one c hc.1.ne')

/-- Algebraic sigmoidal activation `u ↦ u / Real.sqrt (1 + u ^ 2)` from Example 4.1. -/
noncomputable def actSqrtFrac (u : ℝ) : ℝ := u / Real.sqrt (1 + u ^ 2)

/-- `actSqrtFrac` satisfies `(H6)` with constant `L = 1`. -/
theorem isH6Activation_actSqrtFrac : IsH6Activation actSqrtFrac 1 := by
  rw [isH6Activation_iff]
  have hcont : Continuous actSqrtFrac :=
    continuous_id.div ((continuous_const.add (continuous_pow 2)).sqrt) fun u ↦ by positivity
  refine ⟨hcont, zero_lt_one, fun u _ ↦ ?_, fun u _ hu0 ↦ ?_⟩
  · have hsqrt_pos : 0 < Real.sqrt (1 + u ^ 2) := by positivity
    rw [actSqrtFrac, abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
    have hle : |u| ≤ Real.sqrt (1 + u ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    exact hle
  · have hsqrt_pos : 0 < Real.sqrt (1 + u ^ 2) := by positivity
    rw [actSqrtFrac, abs_div, abs_of_pos hsqrt_pos, one_mul, div_lt_iff₀ hsqrt_pos,
      ← mul_one |u|, mul_assoc, one_mul]
    refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr hu0)
    have hgt : 1 < Real.sqrt (1 + u ^ 2) := by
      have h1 : Real.sqrt 1 < Real.sqrt (1 + u ^ 2) :=
        Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hu0])
      rwa [Real.sqrt_one] at h1
    exact hgt

/-- Centered logistic activation `u ↦ 1 / (1 + Real.exp (-u)) - 1 / 2` from Example 4.1. -/
noncomputable def actLogisticCentered (u : ℝ) : ℝ := 1 / (1 + Real.exp (-u)) - 1 / 2

private lemma hasDerivAt_actLogisticCentered (x : ℝ) :
    HasDerivAt actLogisticCentered (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x h1
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (Real.exp (-x) * (-1)) x := h2.const_add 1
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h4 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (-(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2) x := h3.inv hden
  have heq : actLogisticCentered = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ - 1 / 2 := by
    ext t; simp only [actLogisticCentered, one_div]
  rw [heq]
  refine (h4.sub_const (1 / 2)).congr_deriv ?_
  ring

/-- `actLogisticCentered` satisfies `(H6*)` with slope bound `L = 1 / 4`. -/
theorem isH6StarActivation_actLogisticCentered_quarter :
    IsH6StarActivation actLogisticCentered (1 / 4) := by
  rw [isH6StarActivation_iff]
  have hdiff : Differentiable ℝ actLogisticCentered :=
    fun x ↦ (hasDerivAt_actLogisticCentered x).differentiableAt
  refine ⟨hdiff.continuous, by norm_num, fun u hu0 ↦ ?_⟩
  have hf0 : actLogisticCentered 0 = 0 := by norm_num [actLogisticCentered]
  have hd_lt : ∀ c : ℝ, c ≠ 0 → Real.exp (-c) / (1 + Real.exp (-c)) ^ 2 < 1 / 4 := fun c hc ↦ by
    have hexp_ne : Real.exp (-c) ≠ 1 := fun h1 ↦
      hc (neg_eq_zero.mp (Real.exp_injective (h1.trans Real.exp_zero.symm)))
    have hsq : 0 < (1 - Real.exp (-c)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne.symm)
    have hden : 0 < (1 + Real.exp (-c)) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    linarith
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope actLogisticCentered
      (fun x ↦ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) hneg hdiff.continuous.continuousOn
      (fun x _ ↦ hasDerivAt_actLogisticCentered x)
    have hslope : -actLogisticCentered u =
        (Real.exp (-c) / (1 + Real.exp (-c)) ^ 2) * (-u) := by
      rw [hderiv, hf0, zero_sub, zero_sub, div_mul_cancel₀ _ (neg_ne_zero.mpr hu0)]
    have hneg_u : 0 < -u := neg_pos.mpr hneg
    have hfu_neg : actLogisticCentered u < 0 := by
      have : 0 < -actLogisticCentered u := by rw [hslope]; exact mul_pos (by positivity) hneg_u
      linarith
    rw [abs_of_neg hfu_neg, abs_of_neg hneg, hslope]
    exact mul_lt_mul_of_pos_right (hd_lt c hc.2.ne) hneg_u
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope actLogisticCentered
      (fun x ↦ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) hpos hdiff.continuous.continuousOn
      (fun x _ ↦ hasDerivAt_actLogisticCentered x)
    have hslope : actLogisticCentered u =
        (Real.exp (-c) / (1 + Real.exp (-c)) ^ 2) * u := by
      rw [hderiv, hf0, sub_zero, sub_zero, div_mul_cancel₀ _ hu0]
    have hfu_pos : 0 < actLogisticCentered u := by rw [hslope]; exact mul_pos (by positivity) hpos
    rw [abs_of_pos hfu_pos, abs_of_pos hpos, hslope]
    exact mul_lt_mul_of_pos_right (hd_lt c hc.1.ne') hpos

/-- `actLogisticCentered` satisfies `(H6)` with constant `L = 1 / 2`. -/
theorem isH6Activation_actLogisticCentered_half :
    IsH6Activation actLogisticCentered (1 / 2) := by
  rw [isH6Activation_iff]
  have hq := isH6StarActivation_actLogisticCentered_quarter
  rw [isH6StarActivation_iff] at hq
  refine ⟨hq.1, by norm_num, fun u _ ↦ ?_, fun u _ hu0 ↦ ?_⟩
  · have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hden : 1 < 1 + Real.exp (-u) := by linarith
    have hpos : 0 < 1 / (1 + Real.exp (-u)) := by positivity
    have hlt : 1 / (1 + Real.exp (-u)) < 1 := (div_lt_one (by linarith)).mpr hden
    rw [actLogisticCentered, abs_le]
    exact ⟨by linarith, by linarith⟩
  · exact (hq.2.2 u hu0).trans (mul_lt_mul_of_pos_right (by norm_num) (abs_pos.mpr hu0))

/-- Disproof of `(H6)` with `L = 1 / 4` for `actLogisticCentered`: at `u = 2` (`|2| > 1`),
`actLogisticCentered 2 > 1 / 4`. -/
theorem not_isH6Activation_actLogisticCentered_quarter :
    ¬ IsH6Activation actLogisticCentered (1 / 4) := by
  intro h6
  rw [isH6Activation_iff] at h6
  have h2 := h6.2.2.1 2 (by norm_num)
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp_neg2 : Real.exp (-2) < 1 / 3 := by
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hden : 0 < 1 + Real.exp (-2) := by positivity
  have hval : (1 / 4 : ℝ) < actLogisticCentered 2 := by
    dsimp only [actLogisticCentered]
    have hdiv : (3 / 4 : ℝ) < 1 / (1 + Real.exp (-2)) := by
      rw [lt_div_iff₀ hden]
      linarith
    linarith
  linarith [le_abs_self (actLogisticCentered 2)]

/-- Telescoping kernel `∑_{l=0}^∞ |1 / ((l + 1)(l + 2))| = 1`. -/
theorem hasSum_telescoping_kernel :
    HasSum (fun l : ℕ ↦ |(1 / (((l : ℝ) + 1) * ((l : ℝ) + 2)))|) 1 := by
  have heq : (fun l : ℕ ↦ |(1 / (((l : ℝ) + 1) * ((l : ℝ) + 2)))|) =
      fun l : ℕ ↦ 1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + 2) := by
    ext l
    have hpos : 0 ≤ 1 / (((l : ℝ) + 1) * ((l : ℝ) + 2)) := by positivity
    rw [abs_of_nonneg hpos]
    have h1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (l : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [heq, hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum (N : ℕ) : (∑ l ∈ Finset.range N, (1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + 2))) =
        1 - 1 / ((N : ℝ) + 1) := by
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) N
      have hcast : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := fun k ↦ by
        push_cast; ring
      simp_rw [hcast] at hsub
      norm_num at hsub
      simpa only [Finset.sum_sub_distrib, one_div] using hsub
    simp_rw [hsum]
    have hlim : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  · intro l
    have h1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (l : ℝ) + 2 := by positivity
    have hle : 1 / ((l : ℝ) + 2) ≤ 1 / ((l : ℝ) + 1) :=
      one_div_le_one_div_of_le h1 (by linarith)
    linarith

/-- Geometric kernel `∑_{l=0}^∞ |(1 / 2) ^ (l + 1)| = 1`. -/
theorem hasSum_geometric_half_kernel :
    HasSum (fun l : ℕ ↦ |((1 / 2 : ℝ) ^ (l + 1))|) 1 := by
  have hgeom : HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l)
      ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2)
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  rw [hval] at hgeom
  refine hgeom.congr_fun fun l ↦ ?_
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (l + 1) := by positivity
  rw [abs_of_nonneg hpos]; ring

end ActivationsAndSeries

section Example41DiscrepanciesAndConvergence

/-- Literal leakage coefficients from Example 4.1 (`a₂(m) = 1 / (m + 1)`). -/
noncomputable def ex41LiteralA : Fin 3 → ℕ → ℝ
  | 0, m => (1 / 6) * Real.cos (Real.pi * m)
  | 1, m => 1 / ((m : ℝ) + 1)
  | 2, _ => 1 / 2

/-- Disproof of the standing domain condition `|a₂(m)| < 1` and `(H1)` for `ex41LiteralA`:
at `m = 0`, `ex41LiteralA 1 0 = 1`. -/
theorem ex41LiteralA_one_zero : ex41LiteralA 1 0 = 1 := by norm_num [ex41LiteralA]

/-- The matrix `𝓜̂` displayed in Example 4.1 (`arXiv:2502.11016v1`, line 785). -/
noncomputable def ex41PaperMHat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 / 3, -1 / 3, 0], ![0, 2 / 3, -1 / 3], ![0, 0, 0]]

private lemma principalMinor_upperTriangular_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : A 1 0 = 0) (h20 : A 2 0 = 0) (h21 : A 2 1 = 0)
    (hd0 : 0 ≤ A 0 0) (hd1 : 0 ≤ A 1 1) (hd2 : 0 ≤ A 2 2)
    (s : Finset (Fin 3)) : 0 ≤ A.principalMinor s := by
  have heq : A.principalMinor s = ∏ i ∈ s, A i i := by
    rw [Matrix.principalMinor_def]
    have hupper : (A.submatrix (Subtype.val : s → Fin 3) Subtype.val).BlockTriangular id := by
      intro i j hij
      have hlt : j.1 < i.1 := hij
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.det_of_isUpperTriangular hupper]
    exact Finset.prod_coe_sort s fun i ↦ A i i
  rw [heq]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  fin_cases i <;> assumption

/-- `ex41PaperMHat` is a singular M-matrix. -/
theorem ex41PaperMHat_isSingularMMatrix : ex41PaperMHat.IsSingularMMatrix := by
  have hZ : ex41PaperMHat.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex41PaperMHat] <;> norm_num
  have hM : ex41PaperMHat.IsMMatrix :=
    hZ.isMMatrix_iff_forall_principalMinor_nonneg.mpr
      (principalMinor_upperTriangular_fin3 (by norm_num [ex41PaperMHat])
        (by norm_num [ex41PaperMHat]) (by norm_num [ex41PaperMHat])
        (by norm_num [ex41PaperMHat]) (by norm_num [ex41PaperMHat])
        (by norm_num [ex41PaperMHat]))
  have hdet : ex41PaperMHat.det = 0 := by
    rw [Matrix.det_fin_three]; norm_num [ex41PaperMHat]
  exact ⟨hM, hdet⟩

/-- If `G` is set to `1 / 2` globally without shifting `a₂(m) = 1 / (m + 1)` (`a₂⁺ = 1`), the
resulting comparison matrix has negative diagonal entry `-1 / 4` and is not an M-matrix. -/
theorem not_isMMatrix_unshifted_half :
    ¬ (Matrix.of
        ![![(1 / 3 : ℝ), -1 / 3, 0], ![0, -1 / 3, -1 / 3], ![0, 0, -1 / 4]]).IsMMatrix := by
  intro hM
  have hdiag := hM.isP0Matrix.diag_nonneg 2
  norm_num at hdiag

/-- Repaired non-autonomous Hopfield system for Example 4.1 (`a₂(m) = 1 / (m + 2)`). -/
noncomputable def ex41System : DiscreteHopfieldSystem 3 2 where
  a
    | 0, m => (1 / 6) * Real.cos (Real.pi * m)
    | 1, m => 1 / ((m : ℝ) + 2)
    | 2, _ => 1 / 2
  abs_a_lt_one i m := by
    fin_cases i
    · have hcos : |Real.cos (Real.pi * m)| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      linarith
    · have hpos : 0 < (m : ℝ) + 2 := by positivity
      rw [abs_of_pos (by positivity)]
      exact (div_lt_one hpos).mpr (by linarith)
    · norm_num
  ν
    | 0, _ => 1
    | 1, _ => 2
    | 2, _ => 3
  b
    | 0, 1, 0, m => (1 / 6) * Real.sin ((Real.pi / 2) * m)
    | 0, 1, 1, m => (1 / 6) * Real.cos (Real.pi * m)
    | 1, 1, 0, m => (1 / 3) * Real.sin ((Real.pi / 2) * m)
    | 1, 2, 1, m => (1 / 6) * Real.cos (Real.pi * m)
    | 2, 2, 0, m => 1 / (2 * (1 + Real.exp (-m))) - 1 / 4
    | _, _, _, _ => 0
  τ
    | 0, 1, 0, m => ⌊(m : ℝ) / 4⌋.toNat
    | 0, 1, 1, _ => 1
    | 1, 1, 0, _ => 2
    | 1, 2, 1, _ => 3
    | 2, 2, 0, _ => 3
    | _, _, _, _ => 0
  c
    | 0, 0, m => (2 / 3) * Real.tanh m
    | 1, 2, m => (2 / 3) * Real.cos (Real.pi * m)
    | 2, 2, m => Real.cos (Real.pi * m)
    | _, _, _ => 0
  ζ
    | 0, 0, l => 1 / (((l : ℝ) + 1) * ((l : ℝ) + 2))
    | _, _, l => (1 / 2 : ℝ) ^ (l + 1)
  f
    | 0, 1, 0, u => actMinArctan u
    | 0, 1, 1, u => actMinArctan u
    | 1, 1, 0, u => Real.tanh u
    | 1, 2, 1, u => Real.tanh u
    | 2, 2, 0, u => actSqrtFrac u
    | _, _, _, u => Real.tanh u
  g
    | 0, 0, u => actLogisticCentered u
    | _, _, u => (1 / 2) * actLogisticCentered u
  extInput
    | 0, m => 1 / ((m : ℝ) + 1) ^ 2
    | 1, m => (1 / 2 : ℝ) ^ m
    | 2, m => 1 / ((m : ℝ) + 1) ^ 5

/-- Repaired discrete-delay activation bounds `F_{ijp} = 1` for Example 4.1. -/
def ex41F : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ _ ↦ 1

/-- Repaired distributed-delay activation bounds (`G₁₁ = 1 / 2` and `1 / 4` otherwise). -/
noncomputable def ex41G : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 / 2
  | _, _ => 1 / 4

/-- `ex41System` satisfies `(H1)`. -/
theorem ex41System_satisfiesH1 : ex41System.SatisfiesH1 := by
  rw [DiscreteHopfieldSystem.satisfiesH1_iff]
  intro i
  rw [DiscreteHopfieldSystem.aSup_def]
  fin_cases i
  · refine lt_of_le_of_lt (ciSup_le fun m ↦ ?_) (by norm_num : (1 / 6 : ℝ) < 1)
    have hcos : |Real.cos (Real.pi * m)| ≤ 1 := Real.abs_cos_le_one _
    simp only [ex41System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith
  · refine lt_of_le_of_lt (ciSup_le fun m ↦ ?_) (by norm_num : (1 / 2 : ℝ) < 1)
    have hpos : 0 < (m : ℝ) + 2 := by positivity
    simp only [ex41System]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))]
    exact (div_le_div_iff₀ hpos (by norm_num)).mpr (by linarith)
  · have hconst : (fun _ : ℕ ↦ |(1 / 2 : ℝ)|) = fun _ ↦ (1 / 2 : ℝ) := by ext; norm_num
    simp only [ex41System, hconst, ciSup_const (ι := ℕ) (a := (1 / 2 : ℝ))]; norm_num

private lemma tendsto_sub_floor_div_four :
    Tendsto (fun m : ℕ ↦ (m : ℤ) - (⌊(m : ℝ) / 4⌋.toNat : ℤ)) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨(4 * (B + 1)).toNat, fun m hm ↦ ?_⟩
  have hfl_nonneg : 0 ≤ ⌊(m : ℝ) / 4⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_le : (⌊(m : ℝ) / 4⌋ : ℝ) ≤ (m : ℝ) / 4 := Int.floor_le _
  have htoNat_eq : (⌊(m : ℝ) / 4⌋.toNat : ℤ) = ⌊(m : ℝ) / 4⌋ := Int.toNat_of_nonneg hfl_nonneg
  have h4 : 4 * ⌊(m : ℝ) / 4⌋ ≤ (m : ℤ) := by
    have : (4 : ℝ) * (⌊(m : ℝ) / 4⌋ : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hB : 4 * (B + 1) ≤ (m : ℤ) := by
    have h1 : 4 * (B + 1) ≤ ((4 * (B + 1)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((4 * (B + 1)).toNat : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    omega
  omega

private lemma tendsto_sub_const_nat (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (m : ℤ) - (d : ℤ)) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨(B + (d : ℤ)).toNat, fun m hm ↦ by
    have h1 : B + (d : ℤ) ≤ ((B + (d : ℤ)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((B + (d : ℤ)).toNat : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    omega⟩

/-- `ex41System` satisfies `(H2)`. -/
theorem ex41System_satisfiesH2 : ex41System.SatisfiesH2 := by
  rw [DiscreteHopfieldSystem.satisfiesH2_iff]
  refine ⟨fun i ↦ ?_, fun i j p ↦ ?_⟩
  · fin_cases i <;> exact tendsto_sub_const_nat _
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      first
      | exact tendsto_sub_floor_div_four
      | exact tendsto_sub_const_nat _

/-- `ex41System` satisfies `(H3)`. -/
theorem ex41System_satisfiesH3 : ex41System.SatisfiesH3 := by
  rw [DiscreteHopfieldSystem.satisfiesH3_iff]
  refine ⟨fun i j p ↦ ⟨1, fun m ↦ ?_⟩, fun i j ↦ ⟨1, fun m ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp only [ex41System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (simp only [abs_zero]; exact zero_le_one)
      | (rw [abs_mul, abs_of_pos (by positivity)]
         linarith [Real.abs_sin_le_one ((Real.pi / 2) * m)])
      | (rw [abs_mul, abs_of_pos (by positivity)]
         linarith [Real.abs_cos_le_one (Real.pi * m)])
      | (have hexp : 0 < Real.exp (-m) := Real.exp_pos (-m)
         have hden : 2 < 2 * (1 + Real.exp (-m)) := by linarith
         have hpos : 0 < 1 / (2 * (1 + Real.exp (-m))) := by positivity
         have hlt : 1 / (2 * (1 + Real.exp (-m))) < 1 / 2 :=
           (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
         rw [abs_le]; exact ⟨by linarith, by linarith⟩)
  · fin_cases i <;> fin_cases j <;>
      simp only [ex41System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (simp only [abs_zero]; exact zero_le_one)
      | (rw [abs_mul, abs_of_pos (by positivity)]; linarith [(abs_tanh_lt_one (m : ℝ)).le])
      | (rw [abs_mul, abs_of_pos (by positivity)]; linarith [Real.abs_cos_le_one (Real.pi * m)])
      | exact Real.abs_cos_le_one (Real.pi * m)

/-- `ex41System` satisfies `(H4)`. -/
theorem ex41System_satisfiesH4 : ex41System.SatisfiesH4 := by
  rw [DiscreteHopfieldSystem.satisfiesH4_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [ex41System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | exact hasSum_telescoping_kernel
    | exact hasSum_geometric_half_kernel

/-- `ex41System` satisfies `(H5)`. -/
theorem ex41System_satisfiesH5 : ex41System.SatisfiesH5 := by
  rw [DiscreteHopfieldSystem.satisfiesH5_iff]
  intro i
  have hp2 : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine h.congr fun m ↦ ?_
    simp [Nat.cast_add]
  have hp5 : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 5 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5))
    refine h.congr fun m ↦ ?_
    simp [Nat.cast_add]
  fin_cases i <;> simp only [ex41System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact hp2.congr fun m ↦ by rw [abs_of_pos (by positivity)]
  · exact (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr
      fun m ↦ by rw [abs_of_pos (by positivity)]
  · exact hp5.congr fun m ↦ by rw [abs_of_pos (by positivity)]

/-- `ex41System` satisfies `(H6)` with repaired bounds `ex41F` and `ex41G`. -/
theorem ex41System_satisfiesH6 : ex41System.SatisfiesH6 ex41F ex41G := by
  rw [DiscreteHopfieldSystem.satisfiesH6_iff]
  refine ⟨fun i j p ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp only [ex41System, ex41F, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact isH6Activation_actMinArctan
      | exact isH6Activation_tanh
      | exact isH6Activation_actSqrtFrac
  · have hhalf := isH6Activation_actLogisticCentered_half
    rw [isH6Activation_iff] at hhalf
    have hquarter : IsH6Activation (fun u : ℝ ↦ (1 / 2) * actLogisticCentered u) (1 / 4) := by
      rw [isH6Activation_iff]
      refine ⟨continuous_const.mul hhalf.1, by norm_num, fun u hu ↦ ?_, fun u hu hu0 ↦ ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [hhalf.2.2.1 u hu]
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [hhalf.2.2.2 u hu hu0]
    fin_cases i <;> fin_cases j <;>
      simp only [ex41System, ex41G, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact isH6Activation_actLogisticCentered_half
      | exact hquarter

private lemma limsup_const_mul_pos {c : ℝ} (hc : 0 < c) (u : ℕ → ℝ)
    (hnonneg : ∀ m, 0 ≤ u m) (hbdd : ∀ m, u m ≤ 1) :
    Filter.limsup (fun m : ℕ ↦ c * u m) Filter.atTop =
      c * Filter.limsup u Filter.atTop := by
  have hcob_u : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (Eventually.of_forall hnonneg)
  have hcob_cu : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun m ↦ c * u m) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Eventually.of_forall fun m ↦ mul_nonneg hc.le (hnonneg m))
  have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall hbdd)⟩
  have hbdd_cu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m ↦ c * u m) :=
    ⟨c * 1, Filter.eventually_map.mpr
      (Eventually.of_forall fun m ↦ mul_le_mul_of_nonneg_left (hbdd m) hc.le)⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]
    refine Filter.le_limsup_of_le hbdd_u fun b hb ↦ ?_
    rw [div_le_iff₀' hc]
    exact Filter.limsup_le_of_le hcob_cu
      (hb.mono fun m hm ↦ mul_le_mul_of_nonneg_left hm hc.le)
  · refine Filter.le_limsup_of_le hbdd_cu fun b hb ↦ ?_
    rw [← le_div_iff₀' hc]
    exact Filter.limsup_le_of_le hcob_u
      (hb.mono fun m hm ↦ (le_div_iff₀' hc).mpr hm)

private lemma limsup_abs_cos_pi_mul_nat :
    Filter.limsup (fun m : ℕ ↦ |Real.cos (Real.pi * m)|) Filter.atTop = 1 := by
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
      (Eventually.of_forall fun m ↦ Real.abs_cos_le_one _)
  · refine Filter.le_limsup_of_le ⟨1, Filter.eventually_map.mpr
      (Eventually.of_forall fun m ↦ Real.abs_cos_le_one _)⟩ fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    have hval := hN (2 * N) (by omega)
    have hcos : Real.cos (Real.pi * ((2 * N : ℕ) : ℝ)) = 1 := by
      have heq : Real.pi * ((2 * N : ℕ) : ℝ) = (N : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [heq, Real.cos_nat_mul_two_pi]
    rw [hcos, abs_one] at hval
    exact hval

private lemma limsup_abs_sin_half_pi_mul_nat :
    Filter.limsup (fun m : ℕ ↦ |Real.sin ((Real.pi / 2) * m)|) Filter.atTop = 1 := by
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
      (Eventually.of_forall fun m ↦ Real.abs_sin_le_one _)
  · refine Filter.le_limsup_of_le ⟨1, Filter.eventually_map.mpr
      (Eventually.of_forall fun m ↦ Real.abs_sin_le_one _)⟩ fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    have hval := hN (4 * N + 1) (by omega)
    have hsin : Real.sin ((Real.pi / 2) * ((4 * N + 1 : ℕ) : ℝ)) = 1 := by
      have heq : (Real.pi / 2) * ((4 * N + 1 : ℕ) : ℝ) = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hsin, abs_one] at hval
    exact hval

private lemma tendsto_exp_neg_nat : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private lemma limsup_abs_tanh_nat :
    Filter.limsup (fun m : ℕ ↦ |Real.tanh (m : ℝ)|) Filter.atTop = 1 := by
  have ht : Tendsto (fun m : ℕ ↦ |Real.tanh (m : ℝ)|) atTop (𝓝 1) := by
    have htanh_eq (m : ℕ) : Real.tanh (m : ℝ) =
        (1 - Real.exp (-(m : ℝ)) ^ 2) / (1 + Real.exp (-(m : ℝ)) ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp (m : ℝ) * Real.exp (-(m : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmul2 : Real.exp (m : ℝ) * Real.exp (-(m : ℝ)) ^ 2 = Real.exp (-(m : ℝ)) := by
        calc Real.exp (m : ℝ) * Real.exp (-(m : ℝ)) ^ 2
            = (Real.exp (m : ℝ) * Real.exp (-(m : ℝ))) * Real.exp (-(m : ℝ)) := by ring
          _ = Real.exp (-(m : ℝ)) := by rw [hmul, one_mul]
      have hden1 : (Real.exp (m : ℝ) + Real.exp (-(m : ℝ))) / 2 ≠ 0 := by positivity
      have hden2 : 1 + Real.exp (-(m : ℝ)) ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hden1 hden2]
      linear_combination hmul2
    have hsq : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_nat.pow 2
    have hlim : Tendsto (fun m : ℕ ↦ Real.tanh (m : ℝ)) atTop (𝓝 1) := by
      simp_rw [htanh_eq]
      have hnum : Tendsto (fun m : ℕ ↦ 1 - Real.exp (-(m : ℝ)) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
      have hden : Tendsto (fun m : ℕ ↦ 1 + Real.exp (-(m : ℝ)) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsq
      have hdiv1 : Tendsto (fun m : ℕ ↦ (1 - Real.exp (-(m : ℝ)) ^ 2) /
          (1 + Real.exp (-(m : ℝ)) ^ 2)) atTop (𝓝 ((1 : ℝ) / 1)) :=
        hnum.div hden one_ne_zero
      have h11 : (1 : ℝ) / 1 = 1 := by norm_num
      rwa [h11] at hdiv1
    simpa using hlim.abs
  exact ht.limsup_eq

/-- Exact asymptotic comparison matrix `𝓜̂` for the repaired Example 4.1 system. -/
theorem ex41System_mHat_eq :
    ex41System.mHat ex41F ex41G =
      Matrix.of ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, 2 / 3, -1 / 3], ![0, 0, 0]] := by
  have ha0 : ex41System.aLimsup 0 = 1 / 6 := by
    rw [DiscreteHopfieldSystem.aLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.a 0 m|) =
        fun m : ℕ ↦ (1 / 6 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex41System, abs_mul]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Real.abs_cos_le_one _), limsup_abs_cos_pi_mul_nat]
    norm_num
  have ha1 : ex41System.aLimsup 1 = 0 := by
    rw [DiscreteHopfieldSystem.aLimsup_def]
    have ht : Tendsto (fun m : ℕ ↦ |ex41System.a 1 m|) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ |ex41System.a 1 m|) = fun m : ℕ ↦ 1 / ((m : ℝ) + 2) := by
        ext m; simp [ex41System, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      rw [heq]
      have h := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h
    exact ht.limsup_eq
  have ha2 : ex41System.aLimsup 2 = 1 / 2 := by
    rw [DiscreteHopfieldSystem.aLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.a 2 m|) = fun _ ↦ (1 / 2 : ℝ) := by
      ext; norm_num [ex41System]
    rw [heq]; exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).limsup_eq
  have hb010 : ex41System.bLimsup 0 1 0 = 1 / 6 := by
    rw [DiscreteHopfieldSystem.bLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.b 0 1 0 m|) =
        fun m : ℕ ↦ (1 / 6 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex41System, abs_mul]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Real.abs_sin_le_one _), limsup_abs_sin_half_pi_mul_nat]
    norm_num
  have hb011 : ex41System.bLimsup 0 1 1 = 1 / 6 := by
    rw [DiscreteHopfieldSystem.bLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.b 0 1 1 m|) =
        fun m : ℕ ↦ (1 / 6 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex41System, abs_mul]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Real.abs_cos_le_one _), limsup_abs_cos_pi_mul_nat]
    norm_num
  have hb110 : ex41System.bLimsup 1 1 0 = 1 / 3 := by
    rw [DiscreteHopfieldSystem.bLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.b 1 1 0 m|) =
        fun m : ℕ ↦ (1 / 3 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex41System, abs_mul]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Real.abs_sin_le_one _), limsup_abs_sin_half_pi_mul_nat]
    norm_num
  have hb121 : ex41System.bLimsup 1 2 1 = 1 / 6 := by
    rw [DiscreteHopfieldSystem.bLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.b 1 2 1 m|) =
        fun m : ℕ ↦ (1 / 6 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex41System, abs_mul]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Real.abs_cos_le_one _), limsup_abs_cos_pi_mul_nat]
    norm_num
  have hb220 : ex41System.bLimsup 2 2 0 = 1 / 4 := by
    rw [DiscreteHopfieldSystem.bLimsup_def]
    have ht : Tendsto (fun m : ℕ ↦ |ex41System.b 2 2 0 m|) atTop (𝓝 (1 / 4)) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / (2 * (1 + Real.exp (-(m : ℝ)))) - 1 / 4)
          atTop (𝓝 (1 / 4)) := by
        have hden : Tendsto (fun m : ℕ ↦ 2 * (1 + Real.exp (-(m : ℝ)))) atTop (𝓝 2) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_neg_nat)
        have hdiv : Tendsto (fun m : ℕ ↦ 1 / (2 * (1 + Real.exp (-(m : ℝ)))))
            atTop (𝓝 (1 / 2)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
        have hsub : Tendsto (fun m : ℕ ↦ 1 / (2 * (1 + Real.exp (-(m : ℝ)))) - 1 / 4)
            atTop (𝓝 (1 / 2 - 1 / 4)) := hdiv.sub (tendsto_const_nhds (x := (1 / 4 : ℝ)))
        have hq4 : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
        rwa [hq4] at hsub
      have habs : Tendsto (fun m : ℕ ↦ |1 / (2 * (1 + Real.exp (-(m : ℝ)))) - 1 / 4|)
          atTop (𝓝 |(1 / 4 : ℝ)|) := h1.abs
      simpa [ex41System] using habs
    exact ht.limsup_eq
  have hc00 : ex41System.cLimsup 0 0 = 2 / 3 := by
    rw [DiscreteHopfieldSystem.cLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.c 0 0 m|) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * |Real.tanh (m : ℝ)| := by
      ext m; simp [ex41System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun m ↦ (abs_tanh_lt_one m).le), limsup_abs_tanh_nat]
    norm_num
  have hc12 : ex41System.cLimsup 1 2 = 2 / 3 := by
    rw [DiscreteHopfieldSystem.cLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.c 1 2 m|) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex41System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [heq, limsup_const_mul_pos (by norm_num) _ (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Real.abs_cos_le_one _), limsup_abs_cos_pi_mul_nat]
    norm_num
  have hc22 : ex41System.cLimsup 2 2 = 1 := by
    rw [DiscreteHopfieldSystem.cLimsup_def]
    simpa [ex41System] using limsup_abs_cos_pi_mul_nat
  have hb0 (i j : Fin 3) (p : Fin 2) (h : ∀ m, ex41System.b i j p m = 0) :
      ex41System.bLimsup i j p = 0 := by
    rw [DiscreteHopfieldSystem.bLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.b i j p m|) = fun _ ↦ 0 := by ext m; simp [h m]
    rw [heq]; exact (tendsto_const_nhds (x := (0 : ℝ))).limsup_eq
  have hc0 (i j : Fin 3) (h : ∀ m, ex41System.c i j m = 0) :
      ex41System.cLimsup i j = 0 := by
    rw [DiscreteHopfieldSystem.cLimsup_def]
    have heq : (fun m : ℕ ↦ |ex41System.c i j m|) = fun _ ↦ 0 := by ext m; simp [h m]
    rw [heq]; exact (tendsto_const_nhds (x := (0 : ℝ))).limsup_eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [DiscreteHopfieldSystem.mHat_apply, DiscreteHopfieldSystem.dHat_def,
      Fin.sum_univ_two, Matrix.diagonal_apply, ex41F, ex41G,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [ha0, hc00, hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl)]; norm_num
  · rw [hb010, hb011, hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [ha1, hc0 _ _ (by intro; rfl), hb110, hb0 _ _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb121, hc12]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [ha2, hc22, hb220, hb0 _ _ _ (by intro; rfl)]; norm_num

/-- The repaired comparison matrix `ex41System.mHat ex41F ex41G` is a singular M-matrix. -/
theorem ex41System_mHat_isSingularMMatrix :
    (ex41System.mHat ex41F ex41G).IsSingularMMatrix := by
  rw [ex41System_mHat_eq]
  have hZ : (Matrix.of
      ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, 2 / 3, -1 / 3], ![0, 0, 0]]).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hM : (Matrix.of
      ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, 2 / 3, -1 / 3], ![0, 0, 0]]).IsMMatrix :=
    hZ.isMMatrix_iff_forall_principalMinor_nonneg.mpr
      (principalMinor_upperTriangular_fin3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
  have hdet :
      (Matrix.of ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, 2 / 3, -1 / 3], ![0, 0, 0]]).det = 0 := by
    rw [Matrix.det_fin_three]; norm_num
  exact ⟨hM, hdet⟩

/-- Global attractivity of `(0, 0, 0)` for the repaired Example 4.1 system `ex41System`: for all
`σ : ℕ` and `ψ : PastHistory 3`, `ex41System.solution σ ψ (m : ℤ) → 0` as `m → ∞`. -/
theorem ex41System_tendsto_solution_zero (σ : ℕ) (ψ : PastHistory 3) :
    Tendsto (fun m : ℕ ↦ ex41System.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  ex41System.tendsto_solution_zero_of_h6 ex41System_satisfiesH1 ex41System_satisfiesH2
    ex41System_satisfiesH3 ex41System_satisfiesH4 ex41System_satisfiesH5 ex41System_satisfiesH6
    ex41System_mHat_isSingularMMatrix.isMMatrix σ ψ

end Example41DiscrepanciesAndConvergence

end Papers.arxiv_2502_11016
