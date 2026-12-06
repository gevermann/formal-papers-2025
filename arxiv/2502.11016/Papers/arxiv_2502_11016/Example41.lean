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
# Numerical Example 4.1: Analysis, Parameter Discrepancies, and Convergence

Formalization of Section 4, Example 4.1 (lines 724–805) of `arXiv:2502.11016v1`:

1. Activation-function verification for `min (Real.arctan |u|) 1`, `Real.tanh u`,
   `u / Real.sqrt (1 + u ^ 2)`, and `1 / (1 + Real.exp (-u)) - 1 / 2`.
2. Formal disproofs of two parameter discrepancies in the literal statement of Example 4.1:
   - At `m = 0`, `a₂(0) = 1 / (0 + 1) = 1 ∉ (-1, 1)` (`ex41LiteralA_one_zero`), violating both
     the standing domain condition `|a_i(m)| < 1` (`not_abs_lt_one_ex41LiteralA`) and hypothesis
     `(H1)` (`not_satisfiesH1_ex41LiteralA`).
   - For `g₁₁(u) = g₂₃(u) = g₃₃(u) = 1 / (1 + Real.exp (-u)) - 1 / 2`, the bound
     `|g_{ij}(u)| ≤ 1 / 4` for `|u| > 1` fails at `u = 2`
     (`not_isH6Activation_actLogisticCentered_quarter`), while `(H6)` holds with `L = 1 / 2`
     (`isH6Activation_actLogisticCentered_half`) and `(H6*)` holds with `L = 1 / 4`
     (`isH6StarActivation_actLogisticCentered_quarter`). Setting `G_{ij} = 1 / 2` destroys the
     M-matrix property of `𝓜̂` (`ex41System_mHat_half_eq`, `not_isMMatrix_unshifted_half`) and
     `𝓜⁺` (`not_isMMatrix_unshifted_mPlus_half`).
3. Shifted `3`-neuron, `2`-channel system `ex41System` (`a₂(m) = 1 / (m + 2)`, retaining exact
   `g₁₁ = g₂₃ = g₃₃ = actLogisticCentered`, `ex41F = 1`, and `ex41G = 1 / 4`): verification of
   `(H1)`–`(H5)` and `SatisfiesBoundedH6Star`, exact equality `ex41System.mHat ex41F ex41G =
   ex41PaperMHat`, proof that it is a singular M-matrix (`ex41System_mHat_isSingularMMatrix`),
   and global convergence to `(0, 0, 0)` (`ex41System_tendsto_solution_zero`).
4. Literal unshifted Example 4.1 recurrence `IsEx41LiteralSolution` (`a₂(m) = 1 / (m + 1)` and
   `actLogisticCentered`): existence, uniqueness (`ex41Literal_existsUnique_solution`), and global
   convergence to `(0, 0, 0)` for all `σ : ℕ` and `ψ : PastHistory 3`
   (`ex41Literal_tendsto_solution_zero`).

## Main declarations

* `actMinArctan`, `isH6Activation_actMinArctan`, `isH6Activation_tanh`,
  `actSqrtFrac`, `isH6Activation_actSqrtFrac`,
  `actLogisticCentered`, `isH6Activation_actLogisticCentered_half`,
  `isH6StarActivation_actLogisticCentered_quarter`,
  `not_isH6Activation_actLogisticCentered_quarter`
* `ex41LiteralA`, `ex41LiteralA_one_zero`, `not_abs_lt_one_ex41LiteralA`,
  `not_satisfiesH1_ex41LiteralA`, `ex41PaperMHat`, `ex41PaperMHat_isSingularMMatrix`,
  `not_isMMatrix_unshifted_half`, `not_isMMatrix_unshifted_mPlus_half`
* `ex41System`, `ex41F`, `ex41G`, `ex41System_satisfiesH6`,
  `ex41System_satisfiesBoundedH6Star`, `ex41System_mHat_eq`,
  `ex41System_mHat_isSingularMMatrix`, `ex41System_tendsto_solution_zero`
* `IsEx41LiteralSolution`, `ex41Literal_existsUnique_solution`, `ex41Literal_tendsto_solution_zero`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 4, Example 4.1 (lines 724–805).

## Formalization Notes

Two parameter discrepancies in Example 4.1 (`arXiv:2502.11016v1`, lines 726, 759, and 770) are
recorded in `README.md#formalization-notes` and proved here via `ex41LiteralA_one_zero`,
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

/-- `ex41LiteralA` violates the standing domain condition `∀ i m, |a_i(m)| < 1` at `(1, 0)`. -/
theorem not_abs_lt_one_ex41LiteralA : ¬ ∀ i : Fin 3, ∀ m : ℕ, |ex41LiteralA i m| < 1 := by
  intro h
  have h10 := h 1 0
  rw [ex41LiteralA_one_zero, abs_one] at h10
  exact lt_irrefl 1 h10

/-- `ex41LiteralA` violates `(H1)` because `⨆ m : ℕ, |ex41LiteralA 1 m| ≥ 1`. -/
theorem not_satisfiesH1_ex41LiteralA :
    ¬ ∀ i : Fin 3, (⨆ m : ℕ, |ex41LiteralA i m|) < 1 := by
  intro h
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ |ex41LiteralA 1 m|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    dsimp only
    rw [ex41LiteralA.eq_def, abs_of_pos (by positivity)]
    exact (div_le_one hpos).mpr (by linarith)
  have hle : (1 : ℝ) ≤ ⨆ m : ℕ, |ex41LiteralA 1 m| := by
    simpa [ex41LiteralA_one_zero] using le_ciSup hbdd 0
  exact (lt_of_le_of_lt hle (h 1)).false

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

/-- If `G` is set to `1 / 2` in Example 4.1 (`â = (1/6, 0, 1/2)`), the resulting asymptotic
comparison matrix `𝓜̂` has `(2, 2)` entry `1 / 2 - (1 / 2 + 1 / 4) = -1 / 4 < 0` and is not an
M-matrix. -/
theorem not_isMMatrix_unshifted_half :
    ¬ (Matrix.of
        ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, 2 / 3, -1 / 2], ![0, 0, -1 / 4]]).IsMMatrix := by
  intro hM
  have hdiag := hM.isP0Matrix.diag_nonneg 2
  norm_num at hdiag

/-- Under `G = 1 / 2` and unshifted `a₂(m) = 1 / (m + 1)` (`a₂⁺ = 1`), the worst-case comparison
matrix `𝓜⁺` has negative diagonal entries `-1 / 3` and `-1 / 4` and is not an M-matrix. -/
theorem not_isMMatrix_unshifted_mPlus_half :
    ¬ (Matrix.of
        ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, -1 / 3, -1 / 2], ![0, 0, -1 / 4]]).IsMMatrix := by
  intro hM
  have hdiag := hM.isP0Matrix.diag_nonneg 1
  norm_num at hdiag

/-- Non-autonomous Hopfield system for Example 4.1 with minimal 1-step shift `a₂(m) = 1 / (m + 2)`
(to satisfy `|a₂(m)| < 1` at `m = 0`) and exact paper activations `g = actLogisticCentered`. -/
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
  g _ _ u := actLogisticCentered u
  extInput
    | 0, m => 1 / ((m : ℝ) + 1) ^ 2
    | 1, m => (1 / 2 : ℝ) ^ m
    | 2, m => 1 / ((m : ℝ) + 1) ^ 5

/-- Discrete-delay activation bounds `F_{ijp} = 1` from Example 4.1. -/
def ex41F : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ _ ↦ 1

/-- Distributed-delay activation bounds `G_{ij} = 1 / 4` from Example 4.1. -/
noncomputable def ex41G : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 4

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

/-- `ex41System` satisfies `SatisfiesBoundedH6Star` with the paper's exact bounds `ex41F = 1`
and `ex41G = 1 / 4`. -/
theorem ex41System_satisfiesBoundedH6Star :
    ex41System.SatisfiesBoundedH6Star ex41F ex41G := by
  rw [DiscreteHopfieldSystem.satisfiesBoundedH6Star_iff,
    DiscreteHopfieldSystem.satisfiesH6Star_iff]
  refine ⟨⟨fun i j p ↦ ?_, fun _ _ ↦ isH6StarActivation_actLogisticCentered_quarter⟩,
    fun i j p ↦ ⟨1, fun u ↦ ?_⟩, fun _ _ ↦ ⟨1 / 2, fun u ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp only [ex41System, ex41F, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact isH6Activation_actMinArctan.isH6StarActivation
      | exact isH6Activation_tanh.isH6StarActivation
      | exact isH6Activation_actSqrtFrac.isH6StarActivation
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp only [ex41System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact isH6Activation_actMinArctan.abs_le u
      | exact isH6Activation_tanh.abs_le u
      | exact isH6Activation_actSqrtFrac.abs_le u
  · simpa [ex41System] using isH6Activation_actLogisticCentered_half.abs_le u

/-- `ex41System` satisfies `(H6)` if the distributed-delay bound is raised to `G_{ij} = 1 / 2`. -/
theorem ex41System_satisfiesH6 :
    ex41System.SatisfiesH6 ex41F (fun _ _ ↦ 1 / 2) := by
  rw [DiscreteHopfieldSystem.satisfiesH6_iff]
  refine ⟨fun i j p ↦ ?_, fun _ _ ↦ isH6Activation_actLogisticCentered_half⟩
  fin_cases i <;> fin_cases j <;> fin_cases p <;>
    simp only [ex41System, ex41F, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | exact isH6Activation_actMinArctan
    | exact isH6Activation_tanh
    | exact isH6Activation_actSqrtFrac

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

private lemma ex41System_mHat_const (G₀ : ℝ) :
    ex41System.mHat ex41F (fun _ _ ↦ G₀) =
      Matrix.of
        ![![5 / 6 - (2 / 3) * G₀, -1 / 3, 0],
          ![0, 2 / 3, -((2 / 3) * G₀ + 1 / 6)],
          ![0, 0, 1 / 2 - (G₀ + 1 / 4)]] := by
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
      Fin.sum_univ_two, Matrix.diagonal_apply, ex41F,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [ha0, hc00, hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl)]
    simp only [ite_true]; ring
  · rw [hb010, hb011, hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [ha1, hc0 _ _ (by intro; rfl), hb110, hb0 _ _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb121, hc12]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [ha2, hc22, hb220, hb0 _ _ _ (by intro; rfl)]
    simp only [ite_true]; norm_num

/-- Exact asymptotic comparison matrix `𝓜̂` for `ex41System`, matching `ex41PaperMHat`
(`arXiv:2502.11016v1`, line 785) entry-for-entry. -/
theorem ex41System_mHat_eq :
    ex41System.mHat ex41F ex41G = ex41PaperMHat := by
  have hG : ex41G = fun _ _ ↦ (1 / 4 : ℝ) := rfl
  rw [hG, ex41System_mHat_const (1 / 4)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex41PaperMHat] <;> norm_num

/-- Exact asymptotic comparison matrix `𝓜̂` for Example 4.1 when `G = 1 / 2`. -/
theorem ex41System_mHat_half_eq :
    ex41System.mHat ex41F (fun _ _ ↦ 1 / 2) =
      Matrix.of ![![(1 / 2 : ℝ), -1 / 3, 0], ![0, 2 / 3, -1 / 2], ![0, 0, -1 / 4]] := by
  rw [ex41System_mHat_const (1 / 2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Setting `G = 1 / 2` destroys the M-matrix property of `ex41System.mHat`. -/
theorem not_isMMatrix_ex41System_mHat_half :
    ¬ (ex41System.mHat ex41F (fun _ _ ↦ 1 / 2)).IsMMatrix := by
  rw [ex41System_mHat_half_eq]
  exact not_isMMatrix_unshifted_half

/-- `ex41System.mHat ex41F ex41G` is a singular M-matrix. -/
theorem ex41System_mHat_isSingularMMatrix :
    (ex41System.mHat ex41F ex41G).IsSingularMMatrix := by
  rw [ex41System_mHat_eq]
  exact ex41PaperMHat_isSingularMMatrix

/-- Global attractivity of `(0, 0, 0)` for `ex41System`: for all `σ : ℕ` and
`ψ : PastHistory 3`, `ex41System.solution σ ψ (m : ℤ) → 0` as `m → ∞`. -/
theorem ex41System_tendsto_solution_zero (σ : ℕ) (ψ : PastHistory 3) :
    Tendsto (fun m : ℕ ↦ ex41System.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  ex41System.tendsto_solution_zero_of_boundedH6Star ex41System_satisfiesH1 ex41System_satisfiesH2
    ex41System_satisfiesH3 ex41System_satisfiesH4 ex41System_satisfiesH5
    ex41System_satisfiesBoundedH6Star ex41System_mHat_isSingularMMatrix.isMMatrix σ ψ

/-- One-step right-hand side of the literal unshifted Example 4.1 recurrence (with
`ex41LiteralA` and unmodified activations `actLogisticCentered`). -/
noncomputable def ex41LiteralStep (m : ℕ) (x : ℤ → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ex41LiteralA i m * x ((m : ℤ) - (ex41System.ν i m : ℤ)) i +
    (∑ j : Fin 3, ∑ p : Fin 2,
      ex41System.b i j p m * ex41System.f i j p (x ((m : ℤ) - (ex41System.τ i j p m : ℤ)) j)) +
    (∑ j : Fin 3, ex41System.c i j m *
      ∑' l : ℕ, ex41System.ζ i j l * ex41System.g i j (x ((m : ℤ) - (l : ℤ)) j)) +
    ex41System.extInput i m

/-- Unfolding lemma for `ex41LiteralStep`. -/
theorem ex41LiteralStep_def (m : ℕ) (x : ℤ → Fin 3 → ℝ) (i : Fin 3) :
    ex41LiteralStep m x i =
      ex41LiteralA i m * x ((m : ℤ) - (ex41System.ν i m : ℤ)) i +
        (∑ j : Fin 3, ∑ p : Fin 2,
          ex41System.b i j p m *
            ex41System.f i j p (x ((m : ℤ) - (ex41System.τ i j p m : ℤ)) j)) +
        (∑ j : Fin 3, ex41System.c i j m *
          ∑' l : ℕ, ex41System.ζ i j l * ex41System.g i j (x ((m : ℤ) - (l : ℤ)) j)) +
        ex41System.extInput i m := by rfl

/-- Classical solution predicate for the literal unshifted Example 4.1 recurrence (using
`ex41LiteralA` with `a₂(m) = 1 / (m + 1)` and unmodified `g = actLogisticCentered`). -/
def IsEx41LiteralSolution (σ : ℕ) (ψ : PastHistory 3) (x : ℤ → Fin 3 → ℝ) : Prop :=
  (∃ hx : IsBoundedOnNonpos x, historySlice x hx (σ : ℤ) = ψ) ∧
    ∀ m : ℕ, σ ≤ m →
      (∀ i j : Fin 3, Summable fun l : ℕ ↦
        ex41System.ζ i j l * ex41System.g i j (x ((m : ℤ) - (l : ℤ)) j)) ∧
      ∀ i : Fin 3, x ((m : ℤ) + 1) i = ex41LiteralStep m x i

/-- Unfolding lemma for `IsEx41LiteralSolution`. -/
theorem isEx41LiteralSolution_iff (σ : ℕ) (ψ : PastHistory 3) (x : ℤ → Fin 3 → ℝ) :
    IsEx41LiteralSolution σ ψ x ↔
      (∃ hx : IsBoundedOnNonpos x, historySlice x hx (σ : ℤ) = ψ) ∧
        ∀ m : ℕ, σ ≤ m →
          (∀ i j : Fin 3, Summable fun l : ℕ ↦
            ex41System.ζ i j l * ex41System.g i j (x ((m : ℤ) - (l : ℤ)) j)) ∧
          ∀ i : Fin 3, x ((m : ℤ) + 1) i = ex41LiteralStep m x i := by rfl

/-- One-step time-shifted system (`m ↦ m + 1`) for the literal Example 4.1 recurrence, where
`|a₂(m + 1)| = 1 / (m + 2) < 1` for all `m : ℕ`. -/
private noncomputable def ex41LiteralTailSystem : DiscreteHopfieldSystem 3 2 where
  a i m := ex41LiteralA i (m + 1)
  abs_a_lt_one i m := by
    fin_cases i
    · have hcos : |Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ))| ≤ 1 := Real.abs_cos_le_one _
      simp only [ex41LiteralA, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      linarith
    · have hpos : 0 < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      simp only [ex41LiteralA]
      rw [abs_of_pos (by positivity)]
      exact (div_lt_one hpos).mpr (by push_cast; linarith)
    · norm_num [ex41LiteralA]
  ν i m := ex41System.ν i (m + 1)
  b i j p m := ex41System.b i j p (m + 1)
  τ i j p m := ex41System.τ i j p (m + 1)
  c i j m := ex41System.c i j (m + 1)
  ζ := ex41System.ζ
  f := ex41System.f
  g := ex41System.g
  extInput i m := ex41System.extInput i (m + 1)

private lemma limsup_nat_add_one (u : ℕ → ℝ)
    (hnonneg : ∀ m : ℕ, 0 ≤ u m) (hbdd : ∃ C : ℝ, ∀ m : ℕ, u m ≤ C) :
    Filter.limsup (fun m : ℕ ↦ u (m + 1)) Filter.atTop = Filter.limsup u Filter.atTop := by
  obtain ⟨C, hC⟩ := hbdd
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (Eventually.of_forall hnonneg)
  have hcob1 : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ ↦ u (m + 1)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Eventually.of_forall fun m ↦ hnonneg (m + 1))
  have hbdd' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨C, Filter.eventually_map.mpr (Eventually.of_forall hC)⟩
  have hbdd1 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ ↦ u (m + 1)) :=
    ⟨C, Filter.eventually_map.mpr (Eventually.of_forall fun m ↦ hC (m + 1))⟩
  refine le_antisymm ?_ ?_
  · refine Filter.le_limsup_of_le hbdd' fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    exact Filter.limsup_le_of_le hcob1
      (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hN (m + 1) (by omega)⟩)
  · refine Filter.le_limsup_of_le hbdd1 fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    refine Filter.limsup_le_of_le hcob
      (Filter.eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    exact hN k (by omega)

private lemma ex41LiteralTailSystem_satisfiesH1 : ex41LiteralTailSystem.SatisfiesH1 := by
  rw [DiscreteHopfieldSystem.satisfiesH1_iff]
  intro i
  rw [DiscreteHopfieldSystem.aSup_def]
  fin_cases i
  · refine lt_of_le_of_lt (ciSup_le fun m ↦ ?_) (by norm_num : (1 / 6 : ℝ) < 1)
    have hcos : |Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    simp only [ex41LiteralTailSystem, ex41LiteralA, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith
  · refine lt_of_le_of_lt (ciSup_le fun m ↦ ?_) (by norm_num : (1 / 2 : ℝ) < 1)
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    simp only [ex41LiteralTailSystem, ex41LiteralA]
    rw [abs_of_pos (by positivity)]
    exact (div_le_div_iff₀ hpos (by norm_num)).mpr (by push_cast; linarith)
  · refine lt_of_le_of_lt (ciSup_le fun m ↦ ?_) (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [ex41LiteralTailSystem, ex41LiteralA]
    norm_num

private lemma tendsto_sub_floor_succ_div_four :
    Tendsto (fun m : ℕ ↦ (m : ℤ) - (⌊((m + 1 : ℕ) : ℝ) / 4⌋.toNat : ℤ)) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨(4 * (B + 2)).toNat, fun m hm ↦ ?_⟩
  have hfl_nonneg : 0 ≤ ⌊((m + 1 : ℕ) : ℝ) / 4⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_le : (⌊((m + 1 : ℕ) : ℝ) / 4⌋ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 4 := Int.floor_le _
  have htoNat_eq : (⌊((m + 1 : ℕ) : ℝ) / 4⌋.toNat : ℤ) = ⌊((m + 1 : ℕ) : ℝ) / 4⌋ :=
    Int.toNat_of_nonneg hfl_nonneg
  have h4 : 4 * ⌊((m + 1 : ℕ) : ℝ) / 4⌋ ≤ (m : ℤ) + 1 := by
    rw [← @Int.cast_le ℝ]
    push_cast at hfl_le ⊢
    linarith
  have hB : 4 * (B + 2) ≤ (m : ℤ) := by
    have h1 : 4 * (B + 2) ≤ ((4 * (B + 2)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((4 * (B + 2)).toNat : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    omega
  omega

private lemma ex41LiteralTailSystem_satisfiesH2 : ex41LiteralTailSystem.SatisfiesH2 := by
  rw [DiscreteHopfieldSystem.satisfiesH2_iff]
  refine ⟨fun i ↦ ?_, fun i j p ↦ ?_⟩
  · fin_cases i <;> exact tendsto_sub_const_nat _
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      first
      | exact tendsto_sub_floor_succ_div_four
      | exact tendsto_sub_const_nat _

private lemma ex41LiteralTailSystem_satisfiesH3 : ex41LiteralTailSystem.SatisfiesH3 := by
  have h3 := ex41System_satisfiesH3
  rw [DiscreteHopfieldSystem.satisfiesH3_iff] at h3 ⊢
  refine ⟨fun i j p ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨B, hB⟩ := h3.1 i j p
    exact ⟨B, fun m ↦ hB (m + 1)⟩
  · obtain ⟨C, hC⟩ := h3.2 i j
    exact ⟨C, fun m ↦ hC (m + 1)⟩

private lemma ex41LiteralTailSystem_satisfiesH4 : ex41LiteralTailSystem.SatisfiesH4 := by
  have h4 := ex41System_satisfiesH4
  rw [DiscreteHopfieldSystem.satisfiesH4_iff] at h4 ⊢
  exact h4

private lemma ex41LiteralTailSystem_satisfiesH5 : ex41LiteralTailSystem.SatisfiesH5 := by
  have h5 := ex41System_satisfiesH5
  rw [DiscreteHopfieldSystem.satisfiesH5_iff] at h5 ⊢
  intro i
  exact (summable_nat_add_iff 1).mpr (h5 i)

private lemma ex41LiteralTailSystem_satisfiesBoundedH6Star :
    ex41LiteralTailSystem.SatisfiesBoundedH6Star ex41F ex41G := by
  have hb6 := ex41System_satisfiesBoundedH6Star
  rw [DiscreteHopfieldSystem.satisfiesBoundedH6Star_iff,
    DiscreteHopfieldSystem.satisfiesH6Star_iff] at hb6 ⊢
  exact hb6

private lemma ex41LiteralTailSystem_mHat_eq :
    ex41LiteralTailSystem.mHat ex41F ex41G = ex41PaperMHat := by
  have h3 := ex41System_satisfiesH3
  rw [DiscreteHopfieldSystem.satisfiesH3_iff] at h3
  have ha : ∀ i : Fin 3, ex41LiteralTailSystem.aLimsup i = ex41System.aLimsup i := by
    intro i
    rw [DiscreteHopfieldSystem.aLimsup_def, DiscreteHopfieldSystem.aLimsup_def]
    fin_cases i
    · refine limsup_nat_add_one (fun m ↦ |ex41System.a 0 m|) (fun _ ↦ abs_nonneg _)
        ⟨1, fun m ↦ (ex41System.abs_a_lt_one 0 m).le⟩
    · congr 1
      ext m
      simp only [ex41LiteralTailSystem, ex41LiteralA, ex41System]
      push_cast; ring_nf
    · rfl
  have hb : ∀ i j : Fin 3, ∀ p : Fin 2,
      ex41LiteralTailSystem.bLimsup i j p = ex41System.bLimsup i j p := by
    intro i j p
    rw [DiscreteHopfieldSystem.bLimsup_def, DiscreteHopfieldSystem.bLimsup_def]
    obtain ⟨B, hB⟩ := h3.1 i j p
    exact limsup_nat_add_one (fun m ↦ |ex41System.b i j p m|) (fun _ ↦ abs_nonneg _) ⟨B, hB⟩
  have hc : ∀ i j : Fin 3, ex41LiteralTailSystem.cLimsup i j = ex41System.cLimsup i j := by
    intro i j
    rw [DiscreteHopfieldSystem.cLimsup_def, DiscreteHopfieldSystem.cLimsup_def]
    obtain ⟨C, hC⟩ := h3.2 i j
    exact limsup_nat_add_one (fun m ↦ |ex41System.c i j m|) (fun _ ↦ abs_nonneg _) ⟨C, hC⟩
  rw [← ex41System_mHat_eq]
  ext i j
  simp [DiscreteHopfieldSystem.mHat_apply, DiscreteHopfieldSystem.dHat_def, ha, hb, hc]

private lemma ex41LiteralTailSystem_tendsto_solution_zero (σ : ℕ) (ψ : PastHistory 3) :
    Tendsto (fun m : ℕ ↦ ex41LiteralTailSystem.solution σ ψ (m : ℤ)) atTop (𝓝 0) := by
  have hm : (ex41LiteralTailSystem.mHat ex41F ex41G).IsMMatrix := by
    rw [ex41LiteralTailSystem_mHat_eq]
    exact ex41PaperMHat_isSingularMMatrix.isMMatrix
  exact ex41LiteralTailSystem.tendsto_solution_zero_of_boundedH6Star
    ex41LiteralTailSystem_satisfiesH1 ex41LiteralTailSystem_satisfiesH2
    ex41LiteralTailSystem_satisfiesH3 ex41LiteralTailSystem_satisfiesH4
    ex41LiteralTailSystem_satisfiesH5 ex41LiteralTailSystem_satisfiesBoundedH6Star hm σ ψ

private noncomputable def ex41LiteralOneStepHistory (ψ : PastHistory 3) : PastHistory 3 :=
  let x₀ : ℤ → Fin 3 → ℝ := fun t ↦ if ht : t ≤ 0 then ψ ⟨t, ht⟩ else 0
  let v₁ : Fin 3 → ℝ := ex41LiteralStep 0 x₀
  PastHistory.ofBounded
    (fun s : PastIndex ↦ if hs : s.1 = 0 then v₁ else ψ ⟨s.1 + 1, by have := s.2; omega⟩)
    ⟨max ‖ψ‖ ‖v₁‖, fun s ↦ by
      by_cases hs : s.1 = 0
      · simp [hs]
      · simp only [hs, ↓reduceDIte]
        exact (ψ.norm_apply_le_norm _).trans (le_max_left _ _)⟩

private noncomputable def ex41LiteralSolutionFun (σ : ℕ) (ψ : PastHistory 3) (t : ℤ) :
    Fin 3 → ℝ :=
  if σ = 0 then
    ex41LiteralTailSystem.solution 0 (ex41LiteralOneStepHistory ψ) (t - 1)
  else
    ex41LiteralTailSystem.solution (σ - 1) ψ (t - 1)

private lemma ex41LiteralStep_congr_nonpos {m : ℕ} (hm : m = 0)
    {x₁ x₂ : ℤ → Fin 3 → ℝ} (h : ∀ t : ℤ, t ≤ 0 → x₁ t = x₂ t) :
    ex41LiteralStep m x₁ = ex41LiteralStep m x₂ := by
  subst hm
  ext i
  simp only [ex41LiteralStep, Nat.cast_zero, zero_sub]
  have ha : x₁ (-(ex41System.ν i 0 : ℤ)) i = x₂ (-(ex41System.ν i 0 : ℤ)) i :=
    congrFun (h _ (by omega)) i
  have hb : ∀ j : Fin 3, ∀ p : Fin 2,
      x₁ (-(ex41System.τ i j p 0 : ℤ)) j = x₂ (-(ex41System.τ i j p 0 : ℤ)) j :=
    fun j p ↦ congrFun (h _ (by omega)) j
  have hc : ∀ j : Fin 3, ∀ l : ℕ, x₁ (-(l : ℤ)) j = x₂ (-(l : ℤ)) j :=
    fun j l ↦ congrFun (h _ (by omega)) j
  simp_rw [ha, hb, hc]

private lemma isEx41LiteralSolution_iff_eq (σ : ℕ) (ψ : PastHistory 3) (x : ℤ → Fin 3 → ℝ) :
    IsEx41LiteralSolution σ ψ x ↔ x = ex41LiteralSolutionFun σ ψ := by
  have hg_cont : ∀ i j : Fin 3, Continuous (ex41System.g i j) :=
    fun _ _ ↦ isH6Activation_actLogisticCentered_half.continuous
  have h4 := ex41System_satisfiesH4
  rw [DiscreteHopfieldSystem.satisfiesH4_iff] at h4
  constructor
  · intro ⟨⟨hx, hslice⟩, hrec⟩
    by_cases hσ : σ = 0
    · subst hσ
      let y : ℤ → Fin 3 → ℝ := fun t ↦ x (t + 1)
      have hx0 : ∀ (t : ℤ) (ht : t ≤ 0), x t = ψ ⟨t, ht⟩ := fun t ht ↦ by
        have := congrArg (fun p : PastHistory 3 ↦ p ⟨t, ht⟩) hslice
        simpa [historySlice_apply] using this
      have hx_eq_x0 : ∀ t : ℤ, t ≤ 0 →
          x t = (fun u : ℤ ↦ if hu : u ≤ 0 then ψ ⟨u, hu⟩ else 0) t := fun t ht ↦ by
        simp [ht, hx0 t ht]
      have hx1 : x 1 = ex41LiteralStep 0 (fun u : ℤ ↦ if hu : u ≤ 0 then ψ ⟨u, hu⟩ else 0) := by
        ext i
        have hi := (hrec 0 le_rfl).2 i
        simpa [Nat.cast_zero, zero_add] using
          hi.trans (congrFun (ex41LiteralStep_congr_nonpos rfl hx_eq_x0) i)
      have hy_bdd : IsBoundedOnNonpos y := by
        rw [isBoundedOnNonpos_iff]
        refine ⟨max ‖ψ‖ ‖x 1‖, fun s _ ↦ ?_⟩
        by_cases hs0 : s = 0
        · subst hs0; simp [y]
        · have hs1 : s + 1 ≤ 0 := by omega
          simpa [y, hx0 (s + 1) hs1] using
            (ψ.norm_apply_le_norm ⟨s + 1, hs1⟩).trans (le_max_left _ _)
      have hy_slice : historySlice y hy_bdd 0 = ex41LiteralOneStepHistory ψ := by
        ext s i
        simp only [historySlice_apply, zero_add, y, ex41LiteralOneStepHistory,
          PastHistory.ofBounded_apply]
        by_cases hs : s.1 = 0
        · simp [hs, hx1]
        · have hs1 : s.1 + 1 ≤ 0 := by have := s.2; omega
          simp [hs, hx0 (s.1 + 1) hs1]
      have hy_sol :
          ex41LiteralTailSystem.IsClassicalSolution 0 (ex41LiteralOneStepHistory ψ) y := by
        rw [DiscreteHopfieldSystem.isClassicalSolution_iff]
        refine ⟨⟨hy_bdd, hy_slice⟩, fun k _ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
        · have hs := (hrec (k + 1) (by omega)).1 i j
          refine hs.congr fun l ↦ ?_
          simp only [ex41LiteralTailSystem, y]
          congr 2
          exact congrFun (congrArg x (by push_cast; ring)) j
        · have hi := (hrec (k + 1) (by omega)).2 i
          have hadd : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 1 + 1 := by push_cast; ring
          simp only [y, ex41LiteralTailSystem]
          rw [← hadd, hi]
          simp only [ex41LiteralStep]
          have ha_arg : ((k + 1 : ℕ) : ℤ) - (ex41System.ν i (k + 1) : ℤ) =
              ((k : ℤ) - (ex41System.ν i (k + 1) : ℤ)) + 1 := by push_cast; ring
          have hb_arg : ∀ j p, ((k + 1 : ℕ) : ℤ) - (ex41System.τ i j p (k + 1) : ℤ) =
              ((k : ℤ) - (ex41System.τ i j p (k + 1) : ℤ)) + 1 := by
            intro j p; push_cast; ring
          have hc_arg : ∀ l : ℕ, ((k + 1 : ℕ) : ℤ) - (l : ℤ) =
              ((k : ℤ) - (l : ℤ)) + 1 := by
            intro l; push_cast; ring
          simp_rw [ha_arg, hb_arg, hc_arg]
      have hy_eq := hy_sol.eq_solution
      ext t i
      have ht := congrFun (congrArg (fun f : ℤ → Fin 3 → ℝ ↦ f (t - 1)) hy_eq) i
      simpa [y, ex41LiteralSolutionFun, sub_add_cancel] using ht
    · have hσ1 : 1 ≤ σ := Nat.pos_of_ne_zero hσ
      let k₀ : ℕ := σ - 1
      have hkσ : k₀ + 1 = σ := Nat.sub_add_cancel hσ1
      let y : ℤ → Fin 3 → ℝ := fun t ↦ x (t + 1)
      have hy_bdd : IsBoundedOnNonpos y := by
        rw [isBoundedOnNonpos_iff]
        refine ⟨‖ψ‖, fun s _ ↦ ?_⟩
        have hs' : s + 1 - (σ : ℤ) ≤ 0 := by omega
        have hslice_pt : x ((σ : ℤ) + (s + 1 - (σ : ℤ))) = ψ ⟨s + 1 - (σ : ℤ), hs'⟩ := by
          have := congrArg (fun p : PastHistory 3 ↦ p ⟨s + 1 - (σ : ℤ), hs'⟩) hslice
          simpa [historySlice_apply] using this
        have heq : (σ : ℤ) + (s + 1 - (σ : ℤ)) = s + 1 := by ring
        rw [heq] at hslice_pt
        simpa [y, hslice_pt] using ψ.norm_apply_le_norm ⟨s + 1 - (σ : ℤ), hs'⟩
      have hy_slice : historySlice y hy_bdd (k₀ : ℤ) = ψ := by
        ext s i
        have hslice_pt : x ((σ : ℤ) + s.1) = ψ s := by
          have := congrArg (fun p : PastHistory 3 ↦ p s) hslice
          simpa [historySlice_apply] using this
        have heq : (k₀ : ℤ) + s.1 + 1 = (σ : ℤ) + s.1 := by omega
        simp only [historySlice_apply, y]
        rw [heq, hslice_pt]
      have hy_sol : ex41LiteralTailSystem.IsClassicalSolution k₀ ψ y := by
        rw [DiscreteHopfieldSystem.isClassicalSolution_iff]
        refine ⟨⟨hy_bdd, hy_slice⟩, fun k _ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
        · have hs := (hrec (k + 1) (by omega)).1 i j
          refine hs.congr fun l ↦ ?_
          simp only [ex41LiteralTailSystem, y]
          congr 2
          exact congrFun (congrArg x (by push_cast; ring)) j
        · have hi := (hrec (k + 1) (by omega)).2 i
          have hadd : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 1 + 1 := by push_cast; ring
          simp only [y, ex41LiteralTailSystem]
          rw [← hadd, hi]
          simp only [ex41LiteralStep]
          have ha_arg : ((k + 1 : ℕ) : ℤ) - (ex41System.ν i (k + 1) : ℤ) =
              ((k : ℤ) - (ex41System.ν i (k + 1) : ℤ)) + 1 := by push_cast; ring
          have hb_arg : ∀ j p, ((k + 1 : ℕ) : ℤ) - (ex41System.τ i j p (k + 1) : ℤ) =
              ((k : ℤ) - (ex41System.τ i j p (k + 1) : ℤ)) + 1 := by
            intro j p; push_cast; ring
          have hc_arg : ∀ l : ℕ, ((k + 1 : ℕ) : ℤ) - (l : ℤ) =
              ((k : ℤ) - (l : ℤ)) + 1 := by
            intro l; push_cast; ring
          simp_rw [ha_arg, hb_arg, hc_arg]
      have hy_eq := hy_sol.eq_solution
      ext t i
      have ht := congrFun (congrArg (fun f : ℤ → Fin 3 → ℝ ↦ f (t - 1)) hy_eq) i
      simpa [y, ex41LiteralSolutionFun, hσ, k₀, sub_add_cancel] using ht
  · rintro rfl
    by_cases hσ : σ = 0
    · subst hσ
      have hy_bdd :=
        ex41LiteralTailSystem.isBoundedOnNonpos_solution 0 (ex41LiteralOneStepHistory ψ)
      rw [isBoundedOnNonpos_iff] at hy_bdd
      have hx_bdd : IsBoundedOnNonpos (ex41LiteralSolutionFun 0 ψ) := by
        rw [isBoundedOnNonpos_iff]
        obtain ⟨C, hC⟩ := hy_bdd
        refine ⟨C, fun s hs ↦ ?_⟩
        simpa [ex41LiteralSolutionFun] using hC (s - 1) (by omega)
      have hx0 : ∀ (t : ℤ) (ht : t ≤ 0), ex41LiteralSolutionFun 0 ψ t = ψ ⟨t, ht⟩ := by
        intro t ht
        have hle : t - 1 ≤ (0 : ℕ) := by omega
        have hne : t - 1 ≠ 0 := by omega
        simp [ex41LiteralSolutionFun, ex41LiteralTailSystem.solution_of_le 0 _ hle,
          ex41LiteralOneStepHistory, hne]
      have hx_slice : historySlice (ex41LiteralSolutionFun 0 ψ) hx_bdd 0 = ψ := by
        ext s i
        simp [historySlice_apply, hx0 s.1 s.2]
      refine ⟨⟨hx_bdd, hx_slice⟩, fun m _ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
      · exact ex41System.summable_distributedTerm_of_isBoundedOnNonpos hx_bdd
          (h4 i j).summable (hg_cont i j) (m : ℤ)
      · by_cases hm0 : m = 0
        · subst hm0
          have hx1 : ex41LiteralSolutionFun 0 ψ ((0 : ℕ) + 1 : ℤ) =
              ex41LiteralStep 0 (fun u : ℤ ↦ if hu : u ≤ 0 then ψ ⟨u, hu⟩ else 0) := by
            simp [ex41LiteralSolutionFun, ex41LiteralTailSystem.solution_of_le 0 _ (le_refl 0),
              ex41LiteralOneStepHistory]
          have hcongr := ex41LiteralStep_congr_nonpos
            (x₁ := fun u : ℤ ↦ if hu : u ≤ 0 then ψ ⟨u, hu⟩ else 0)
            (x₂ := ex41LiteralSolutionFun 0 ψ) rfl fun t ht ↦ by simp [ht, hx0 t ht]
          simpa [Nat.cast_zero, zero_add] using congrFun (hx1.trans hcongr) i
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
          have hstep := ex41LiteralTailSystem.solution_step 0 (ex41LiteralOneStepHistory ψ)
            (Nat.zero_le k) i
          have hadd : ((k + 1 : ℕ) : ℤ) + 1 - 1 = (k : ℤ) + 1 := by push_cast; ring
          have ha_arg : (k : ℤ) + 1 - (ex41System.ν i (k + 1) : ℤ) - 1 =
              (k : ℤ) - (ex41System.ν i (k + 1) : ℤ) := by ring
          have hb_arg : ∀ j p, (k : ℤ) + 1 - (ex41System.τ i j p (k + 1) : ℤ) - 1 =
              (k : ℤ) - (ex41System.τ i j p (k + 1) : ℤ) := by intro j p; ring
          have hc_arg : ∀ l : ℕ, (k : ℤ) + 1 - (l : ℤ) - 1 = (k : ℤ) - (l : ℤ) := by
            intro l; ring
          simpa [ex41LiteralSolutionFun, ex41LiteralStep, ex41LiteralTailSystem, Nat.cast_add_one,
            hadd, ha_arg, hb_arg, hc_arg] using hstep
    · have hσ1 : 1 ≤ σ := Nat.pos_of_ne_zero hσ
      let k₀ : ℕ := σ - 1
      have hy_bdd := ex41LiteralTailSystem.isBoundedOnNonpos_solution k₀ ψ
      rw [isBoundedOnNonpos_iff] at hy_bdd
      have hx_bdd : IsBoundedOnNonpos (ex41LiteralSolutionFun σ ψ) := by
        rw [isBoundedOnNonpos_iff]
        obtain ⟨C, hC⟩ := hy_bdd
        refine ⟨C, fun s hs ↦ ?_⟩
        simpa [ex41LiteralSolutionFun, hσ] using hC (s - 1) (by omega)
      have hx_slice : historySlice (ex41LiteralSolutionFun σ ψ) hx_bdd (σ : ℤ) = ψ := by
        ext s i
        have hle : (σ : ℤ) + s.1 - 1 ≤ (k₀ : ℤ) := by omega
        have heq : (σ : ℤ) + s.1 - 1 - (k₀ : ℤ) = s.1 := by omega
        simp only [historySlice_apply, ex41LiteralSolutionFun, hσ, ite_false]
        rw [ex41LiteralTailSystem.solution_of_le k₀ ψ hle]
        simp [heq]
      refine ⟨⟨hx_bdd, hx_slice⟩, fun m hm ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
      · exact ex41System.summable_distributedTerm_of_isBoundedOnNonpos hx_bdd
          (h4 i j).summable (hg_cont i j) (m : ℤ)
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
        have hk : k₀ ≤ k := by omega
        have hstep := ex41LiteralTailSystem.solution_step k₀ ψ hk i
        have hadd : ((k + 1 : ℕ) : ℤ) + 1 - 1 = (k : ℤ) + 1 := by push_cast; ring
        have ha_arg : (k : ℤ) + 1 - (ex41System.ν i (k + 1) : ℤ) - 1 =
            (k : ℤ) - (ex41System.ν i (k + 1) : ℤ) := by ring
        have hb_arg : ∀ j p, (k : ℤ) + 1 - (ex41System.τ i j p (k + 1) : ℤ) - 1 =
            (k : ℤ) - (ex41System.τ i j p (k + 1) : ℤ) := by intro j p; ring
        have hc_arg : ∀ l : ℕ, (k : ℤ) + 1 - (l : ℤ) - 1 = (k : ℤ) - (l : ℤ) := by
          intro l; ring
        simpa [ex41LiteralSolutionFun, hσ, k₀, ex41LiteralStep, ex41LiteralTailSystem,
          Nat.cast_add_one, hadd, ha_arg, hb_arg, hc_arg] using hstep

/-- For every initial time `σ : ℕ` and bounded initial history `ψ : PastHistory 3`, the literal
unshifted Example 4.1 recurrence (`a₂(m) = 1 / (m + 1)` and `g = actLogisticCentered`) admits a
unique classical solution. -/
theorem ex41Literal_existsUnique_solution (σ : ℕ) (ψ : PastHistory 3) :
    ∃! x : ℤ → Fin 3 → ℝ, IsEx41LiteralSolution σ ψ x :=
  ⟨ex41LiteralSolutionFun σ ψ, (isEx41LiteralSolution_iff_eq σ ψ _).mpr rfl,
    fun _ hx ↦ (isEx41LiteralSolution_iff_eq σ ψ _).mp hx⟩

/-- Every classical solution `x` of the literal unshifted Example 4.1 recurrence
(`a₂(m) = 1 / (m + 1)` and `g = actLogisticCentered`) converges to `(0, 0, 0)` as `m → ∞` for
every `σ : ℕ` and `ψ : PastHistory 3`. -/
theorem ex41Literal_tendsto_solution_zero (σ : ℕ) (ψ : PastHistory 3)
    {x : ℤ → Fin 3 → ℝ} (hx : IsEx41LiteralSolution σ ψ x) :
    Tendsto (fun m : ℕ ↦ x (m : ℤ)) atTop (𝓝 0) := by
  have hx_eq : x = ex41LiteralSolutionFun σ ψ := (isEx41LiteralSolution_iff_eq σ ψ x).mp hx
  rw [hx_eq, ← tendsto_add_atTop_iff_nat 1]
  by_cases hσ : σ = 0
  · subst hσ
    simpa [ex41LiteralSolutionFun] using
      ex41LiteralTailSystem_tendsto_solution_zero 0 (ex41LiteralOneStepHistory ψ)
  · simpa [ex41LiteralSolutionFun, hσ] using
      ex41LiteralTailSystem_tendsto_solution_zero (σ - 1) ψ

end Example41DiscrepanciesAndConvergence

end Papers.arxiv_2502_11016
