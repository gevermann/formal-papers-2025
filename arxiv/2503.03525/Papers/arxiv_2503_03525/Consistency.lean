module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03525.Continuous
public import Papers.arxiv_2503_03525.ScaledNorms

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Consistency, Truncation Errors, and Analytic Estimates for Radial HMHF

Analytic Lipschitz bounds, guarded supremum norms, finite-difference Taylor consistency and error
recursions, truncation bounds, discrete singular/logarithmic sums, and trigonometric convexity
inequalities for Sections 4–5 of Nam Anh Nguyen and Arnold Reusken (`arXiv:2503.03525`,
`HMHFdiscreteRevision.tex`).

## Main declarations
* `Papers.arxiv_2503_03525.hasDerivAt_hmhfNonlinFactor_zero`,
  `Papers.arxiv_2503_03525.differentiable_hmhfNonlinFactor`,
  `Papers.arxiv_2503_03525.abs_deriv_hmhfNonlinFactor_le`,
  `Papers.arxiv_2503_03525.abs_hmhfNonlinFactor_sub_le`
* `Papers.arxiv_2503_03525.supNormIcc`, `Papers.arxiv_2503_03525.supNormRect`,
  `Papers.arxiv_2503_03525.partialXSupNorm`, `Papers.arxiv_2503_03525.partialTSupNorm`,
  `Papers.arxiv_2503_03525.bddAbove_partialX_and_partialT_of_contDiff`
* `Papers.arxiv_2503_03525.timeTruncError`, `Papers.arxiv_2503_03525.firstSpaceTruncError`,
  `Papers.arxiv_2503_03525.secondSpaceTruncError`,
  `Papers.arxiv_2503_03525.discretizationError`,
  `Papers.arxiv_2503_03525.inhomog_consistency_eq`, `Papers.arxiv_2503_03525.consistency_eq`,
  `Papers.arxiv_2503_03525.discretizationError_step_eq_of_isInhomogeneous`,
  `Papers.arxiv_2503_03525.discretizationError_step_eq`
* `Papers.arxiv_2503_03525.norm_timeTruncError_le`,
  `Papers.arxiv_2503_03525.norm_firstSpaceTruncError_le`,
  `Papers.arxiv_2503_03525.norm_secondSpaceTruncError_le`,
  `Papers.arxiv_2503_03525.norm_gridDiagPow_neg_one_gridRestrict_le`,
  `Papers.arxiv_2503_03525.norm_gridRestrict_timeNode_succ_sub_le`,
  `Papers.arxiv_2503_03525.norm_gridDiagPow_neg_gridRestrict_le_supNormIcc_derivWithin`
* `Papers.arxiv_2503_03525.sqrt_meshStep_mul_sum_gridPoint_rpow_le`,
  `Papers.arxiv_2503_03525.sum_inv_succ_le_abs_log_meshStep`,
  `Papers.arxiv_2503_03525.scaledL2Norm_gridDiagPow_neg_half_firstSpaceTruncError_le`
* `Papers.arxiv_2503_03525.convexOn_sin_sq_Icc`,
  `Papers.arxiv_2503_03525.sin_sq_sub_sin_sq_le_sin_two_mul`,
  `Papers.arxiv_2503_03525.sin_sq_sub_sin_sq_sub_two_mul_hmhfNonlinFactor_le_sq`

## Source correspondence
`HMHFdiscreteRevision.tex`:
* Section 4 (`\label{lemma8}`, lines 357–369): `hasDerivAt_hmhfNonlinFactor_zero`,
  `differentiable_hmhfNonlinFactor`, `abs_deriv_hmhfNonlinFactor_le`, `abs_hmhfNonlinFactor_sub_le`.
* Section 4 (`\label{erreq1}`, lines 371–401): `supNormIcc`, `supNormRect`,
  `partialXSupNorm`, `partialTSupNorm`, `timeTruncError`, `firstSpaceTruncError`,
  `secondSpaceTruncError`, `discretizationError`, `inhomog_consistency_eq`, `consistency_eq`,
  `discretizationError_step_eq_of_isInhomogeneous`, `discretizationError_step_eq`.
* Section 4 (`\label{erreq4}`, lines 426–492): `norm_timeTruncError_le`,
  `norm_firstSpaceTruncError_le`, `norm_secondSpaceTruncError_le`,
  `norm_gridDiagPow_neg_one_gridRestrict_le`, `norm_gridDiagPow_neg_gridRestrict_le`,
  `norm_gridRestrict_timeNode_succ_sub_le`,
  `norm_gridDiagPow_neg_gridRestrict_le_supNormIcc_derivWithin`,
  `sqrt_meshStep_mul_sum_gridPoint_rpow_le`, `sum_inv_succ_le_abs_log_meshStep`,
  `scaledL2Norm_gridDiagPow_neg_half_firstSpaceTruncError_le`.
* Section 5 (`\label{energy_lemma}`, lines 546–550 and line 581): `convexOn_sin_sq_Icc`,
  `sin_sq_sub_sin_sq_le_sin_two_mul`, `sin_sq_sub_sin_sq_sub_two_mul_hmhfNonlinFactor_le_sq`.

## Formalization Notes
None. -/

@[expose] public section
open scoped Topology Matrix Nat
namespace Papers.arxiv_2503_03525

/-! ### 1. Global Differentiability and Lipschitz Estimate for the Nonlinear Factor -/

/-- At `0`, the nonlinear factor `hmhfNonlinFactor` is differentiable with derivative `0`. -/
theorem hasDerivAt_hmhfNonlinFactor_zero : HasDerivAt hmhfNonlinFactor 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < min (Real.pi / 4) (ε / 2) := lt_min (by positivity [Real.pi_pos]) (half_pos hε)
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))
    self_mem_nhdsWithin] with t ⟨htball, ht0⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htball
  have ht_pi : |2 * t| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos two_pos]; linarith [lt_of_lt_of_le htball (min_le_left _ _)]
  have hcos_le : Real.cos (2 * t) ≤ hmhfNonlinFactor t := by
    rw [hmhfNonlinFactor_def]; exact Real.cos_le_sinc ht_pi
  have hle_one : hmhfNonlinFactor t ≤ 1 := by
    rw [hmhfNonlinFactor_def]; exact Real.sinc_le_one (2 * t)
  have habs_pos : 0 < |t| := abs_pos.mpr ht0
  have hdiff : |hmhfNonlinFactor t - 1| ≤ 2 * |t| ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_one), sq_abs]
    linarith [sq_le_sq.mpr (Real.abs_sin_le_abs (x := t)),
      Real.cos_two_mul' t, Real.cos_sq_add_sin_sq t]
  rw [zero_add, hmhfNonlinFactor_zero, smul_eq_mul, Real.dist_eq, sub_zero, abs_mul, abs_inv]
  exact ((mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr habs_pos.le)).trans_eq
    (by field_simp [habs_pos.ne'] : |t|⁻¹ * (2 * |t| ^ 2) = 2 * |t|)).trans_lt
    (by linarith [lt_of_lt_of_le htball (min_le_right _ _)])

private lemma hasDerivAt_hmhfNonlinFactor_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt hmhfNonlinFactor
      (((2 * y * Real.cos (2 * y) - Real.sin (2 * y)) / (2 * y) ^ 2) * 2) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
  exact ((Real.hasDerivAt_sinc_of_ne_zero (mul_ne_zero two_ne_zero hy)).comp y
    hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall hmhfNonlinFactor_def)
/-- The nonlinear factor `hmhfNonlinFactor` is everywhere differentiable on `ℝ`. -/
theorem differentiable_hmhfNonlinFactor : Differentiable ℝ hmhfNonlinFactor := fun y ↦ by
  rcases eq_or_ne y 0 with rfl | hy
  · exact hasDerivAt_hmhfNonlinFactor_zero.differentiableAt
  · exact (hasDerivAt_hmhfNonlinFactor_of_ne_zero hy).differentiableAt

private lemma abs_sin_sub_mul_cos_le_cube_div_three {w : ℝ} (hw : 0 ≤ w) :
    |Real.sin w - w * Real.cos w| ≤ w ^ 3 / 3 := by
  let h : ℝ → ℝ := fun u ↦ Real.sin u - u * Real.cos u
  have hdh : ∀ u : ℝ, HasDerivAt h (u * Real.sin u) u := fun u ↦
    ((Real.hasDerivAt_sin u).sub
      ((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u))).congr_deriv (by ring)
  have hcube : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (u ^ 2) u := fun u ↦
    (((hasDerivAt_id' u).pow 3).div_const 3).congr_deriv (by ring)
  have hmono : ∀ σ : ℝ, |σ| ≤ 1 → MonotoneOn (fun s ↦ s ^ 3 / 3 + σ * h s) (Set.Ici 0) :=
    fun σ hσ ↦ by
      have hdf : ∀ u : ℝ, HasDerivAt (fun s ↦ s ^ 3 / 3 + σ * h s)
          (u ^ 2 + σ * (u * Real.sin u)) u := fun u ↦ (hcube u).add ((hdh u).const_mul σ)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ ↦ (hdf u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [interior_Ici] at hu; rw [(hdf u).deriv]
      have hprod : |σ * (u * Real.sin u)| ≤ u ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hu]
        have hsin : |Real.sin u| ≤ u := Real.abs_sin_le_abs.trans_eq (abs_of_pos hu)
        exact (mul_le_mul hσ (mul_le_mul_of_nonneg_left hsin hu.le)
          (mul_nonneg hu.le (abs_nonneg _)) zero_le_one).trans_eq (by ring)
      linarith [(abs_le.mp hprod).1]
  have h1 : 0 ≤ w ^ 3 / 3 + (-1) * h w := by
    simpa [h] using hmono (-1) (by norm_num) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hw hw
  have h2 : 0 ≤ w ^ 3 / 3 + 1 * h w := by
    simpa [h] using hmono 1 (by norm_num) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hw hw
  exact abs_le.mpr ⟨by dsimp [h] at h2; linarith, by dsimp [h] at h1; linarith⟩
/-- Pointwise derivative bound `|deriv hmhfNonlinFactor y| ≤ (4 / 3) * |y|` for all `y : ℝ`. -/
theorem abs_deriv_hmhfNonlinFactor_le (y : ℝ) : |deriv hmhfNonlinFactor y| ≤ (4 / 3) * |y| := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [hasDerivAt_hmhfNonlinFactor_zero.deriv]; simp
  · rw [(hasDerivAt_hmhfNonlinFactor_of_ne_zero hy).deriv]
    set w : ℝ := 2 * |y|; have hw_pos : 0 < w := mul_pos two_pos (abs_pos.mpr hy)
    have hnum : |2 * y * Real.cos (2 * y) - Real.sin (2 * y)| = |Real.sin w - w * Real.cos w| := by
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · rw [show 2 * y = -w by simp [w, abs_of_neg hneg], Real.cos_neg, Real.sin_neg,
          show -w * Real.cos w - -Real.sin w = Real.sin w - w * Real.cos w by ring]
      · rw [show 2 * y = w by simp [w, abs_of_pos hpos], abs_sub_comm]
    rw [abs_mul, abs_div, hnum, show |(2 * y) ^ 2| = w ^ 2 by rw [abs_pow, abs_mul,
      abs_of_pos two_pos], show |(2 : ℝ)| = 2 by norm_num]
    calc
      |Real.sin w - w * Real.cos w| / w ^ 2 * 2 ≤ (w ^ 3 / 3) / w ^ 2 * 2 := by
        gcongr; exact abs_sin_sub_mul_cos_le_cube_div_three hw_pos.le
      _ = (4 / 3) * |y| := by field_simp [hw_pos.ne']; dsimp [w]; ring
/-- Local Lipschitz bound on `hmhfNonlinFactor` with factor `(4 / 3) * max |y| |z|`. -/
theorem abs_hmhfNonlinFactor_sub_le (y z : ℝ) :
    |hmhfNonlinFactor y - hmhfNonlinFactor z| ≤ (4 / 3) * max |y| |z| * |y - z| := by
  have hseg : ∀ a b : ℝ, a ≤ b →
      |hmhfNonlinFactor b - hmhfNonlinFactor a| ≤ (4 / 3) * max |b| |a| * |b - a| := by
    intro a b hab
    have hbound : ∀ x ∈ Set.Icc a b, ‖deriv hmhfNonlinFactor x‖ ≤ (4 / 3) * max |b| |a| := by
      intro x hx; have hx_abs : |x| ≤ max |b| |a| := abs_le.mpr
        ⟨by linarith [hx.1, neg_abs_le a, le_max_right |b| |a|],
          by linarith [hx.2, le_abs_self b, le_max_left |b| |a|]⟩
      rw [Real.norm_eq_abs]; exact (abs_deriv_hmhfNonlinFactor_le x).trans (by nlinarith)
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ differentiable_hmhfNonlinFactor x) hbound
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rcases le_total z y with hzy | hyz
  · exact hseg z y hzy
  · rw [abs_sub_comm, max_comm, abs_sub_comm y z]; exact hseg y z hyz

/-! ### 2. Guarded Supremum Norms on `[0, 1]` and `[0, 1] × [0, T]` -/

/-- Guarded supremum norm `sup_{x ∈ [0, 1]} |f x|` on `Set.Icc 0 1`. -/
noncomputable def supNormIcc (f : ℝ → ℝ) : ℝ := sSup ((fun x : ℝ ↦ |f x|) '' Set.Icc 0 1)
/-- Definitional unfolding of `supNormIcc`. -/
theorem supNormIcc_def (f : ℝ → ℝ) : supNormIcc f = sSup ((fun x : ℝ ↦ |f x|) '' Set.Icc 0 1) := rfl
/-- Nonnegativity `0 ≤ supNormIcc f`. -/
theorem supNormIcc_nonneg (f : ℝ → ℝ) : 0 ≤ supNormIcc f := by
  rw [supNormIcc_def]; exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (f x))
/-- Pointwise bound `|f x| ≤ supNormIcc f` on `Set.Icc 0 1` under `BddAbove`. -/
theorem abs_le_supNormIcc {f : ℝ → ℝ} (hf : BddAbove ((fun x : ℝ ↦ |f x|) '' Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : |f x| ≤ supNormIcc f := le_csSup hf ⟨x, hx, rfl⟩
/-- Upper-bound characterization of `supNormIcc f ≤ C` under `BddAbove`. -/
theorem supNormIcc_le_iff {f : ℝ → ℝ} (hf : BddAbove ((fun x : ℝ ↦ |f x|) '' Set.Icc 0 1))
    {C : ℝ} : supNormIcc f ≤ C ↔ ∀ x ∈ Set.Icc 0 1, |f x| ≤ C := by
  rw [supNormIcc_def, csSup_le_iff hf ⟨|f 0|, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩,
    Set.forall_mem_image]
/-- Any function continuous on `Set.Icc 0 1` has `|f|` bounded above on `Set.Icc 0 1`. -/
theorem bddAbove_abs_image_Icc_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    BddAbove ((fun x : ℝ ↦ |f x|) '' Set.Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove

/-- Guarded supremum norm `sup_{(x, t) ∈ [0, 1] × [0, T]} |f x t|` on `[0, 1] × [0, T]`. -/
noncomputable def supNormRect (T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))
/-- Definitional unfolding of `supNormRect`. -/
theorem supNormRect_def (T : ℝ) (f : ℝ → ℝ → ℝ) :
    supNormRect T f = sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)) := rfl
/-- Nonnegativity `0 ≤ supNormRect T f`. -/
theorem supNormRect_nonneg (T : ℝ) (f : ℝ → ℝ → ℝ) : 0 ≤ supNormRect T f := by
  rw [supNormRect_def]
  exact Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg (f p.1 p.2))
/-- Pointwise bound `|f x t| ≤ supNormRect T f` on `Set.Icc 0 1 ×ˢ Set.Icc 0 T` under `BddAbove`. -/
theorem abs_le_supNormRect {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 T) : |f x t| ≤ supNormRect T f :=
  le_csSup hf ⟨(x, t), ⟨hx, ht⟩, rfl⟩
/-- Upper-bound characterization of `supNormRect T f ≤ C` for `0 ≤ T` under `BddAbove`. -/
theorem supNormRect_le_iff {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ}
    (hf : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) {C : ℝ} :
    supNormRect T f ≤ C ↔ ∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T, |f x t| ≤ C := by
  have hne : ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)).Nonempty :=
    ⟨|f 0 0|, (0, 0), ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr hT⟩, rfl⟩
  rw [supNormRect_def, csSup_le_iff hf hne, Set.forall_mem_image]
  exact ⟨fun h x hx t ht ↦ @h (x, t) ⟨hx, ht⟩, fun h p hp ↦ h p.1 hp.1 p.2 hp.2⟩
/-- Joint continuity on `Set.Icc 0 1 ×ˢ Set.Icc 0 T` implies `BddAbove` for `|f|`. -/
theorem bddAbove_abs_image_rect_of_continuousOn {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 T)) :
    BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)) :=
  ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hf.abs).bddAbove

/-- Guarded supremum norm of `partialX j u` on `[0, 1] × [0, T]`. -/
noncomputable def partialXSupNorm (j : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  supNormRect T (partialX j u)
/-- Definitional unfolding of `partialXSupNorm`. -/
theorem partialXSupNorm_def (j : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    partialXSupNorm j T u = supNormRect T (partialX j u) := rfl
/-- Nonnegativity `0 ≤ partialXSupNorm j T u`. -/
theorem partialXSupNorm_nonneg (j : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : 0 ≤ partialXSupNorm j T u :=
  supNormRect_nonneg T (partialX j u)
/-- Pointwise bound `|partialX j u x t| ≤ partialXSupNorm j T u` on `[0, 1] × [0, T]`. -/
theorem abs_partialX_le_partialXSupNorm {j : ℕ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : BddAbove ((fun p : ℝ × ℝ ↦ |partialX j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 T) :
    |partialX j u x t| ≤ partialXSupNorm j T u := abs_le_supNormRect hu hx ht

/-- Guarded supremum norm of `partialT T j u` on `[0, 1] × [0, T]`. -/
noncomputable def partialTSupNorm (j : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  supNormRect T (partialT T j u)
/-- Definitional unfolding of `partialTSupNorm`. -/
theorem partialTSupNorm_def (j : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    partialTSupNorm j T u = supNormRect T (partialT T j u) := rfl
/-- Nonnegativity `0 ≤ partialTSupNorm j T u`. -/
theorem partialTSupNorm_nonneg (j : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : 0 ≤ partialTSupNorm j T u :=
  supNormRect_nonneg T (partialT T j u)
/-- Pointwise bound `|partialT T j u x t| ≤ partialTSupNorm j T u` on `[0, 1] × [0, T]`. -/
theorem abs_partialT_le_partialTSupNorm {j : ℕ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : BddAbove ((fun p : ℝ × ℝ ↦ |partialT T j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 T) :
    |partialT T j u x t| ≤ partialTSupNorm j T u := abs_le_supNormRect hu hx ht

private lemma contDiff_iteratedDeriv_fst :
    ∀ {k j : ℕ}, j ≤ k → ∀ {v : ℝ → ℝ → ℝ}, ContDiff ℝ k v.uncurry →
      ContDiff ℝ (k - j : ℕ) (fun p : ℝ × ℝ ↦ iteratedDeriv j (fun s ↦ v s p.2) p.1)
  | _, 0, _, _, hv => hv
  | k, j + 1, hj, v, hv => by
      let w : ℝ → ℝ → ℝ := fun x t ↦ iteratedDeriv j (fun s ↦ v s t) x
      have hw := contDiff_iteratedDeriv_fst (Nat.le_of_succ_le hj) hv
      have hfd : ContDiff ℝ ((k - j : ℕ) - 1 : ℕ) (fderiv ℝ w.uncurry) :=
        hw.fderiv_right (by exact_mod_cast (show (k - j - 1 : ℕ) + 1 ≤ k - j by omega))
      have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (j + 1) (fun s ↦ v s p.2) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ w.uncurry p (1, 0) := by
        ext ⟨x, t⟩; rw [iteratedDeriv_succ]
        have hw_d : DifferentiableAt ℝ w.uncurry (x, t) :=
          (hw.of_le (by exact_mod_cast (show 1 ≤ k - j by omega))).differentiable one_ne_zero (x, t)
        exact ((hw_d.hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt).deriv
      rw [heq, show k - (j + 1) = k - j - 1 by omega]; exact hfd.clm_apply contDiff_const

/-- Global `C^4` regularity of `u.uncurry` yields slice `C^4`/`C^2` regularity and `BddAbove` for
`partialX j u` (`j ≤ 4`) and `partialT T j u` (`j ≤ 2`) on `[0, 1] × [0, T]`. -/
theorem bddAbove_partialX_and_partialT_of_contDiff (T : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 u.uncurry) :
    (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (fun x ↦ u x t) (Set.Icc 0 1)) ∧
      (∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T)) ∧
      (∀ j ≤ 4,
        BddAbove ((fun p : ℝ × ℝ ↦ |partialX j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) ∧
      (∀ j ≤ 2,
        BddAbove ((fun p : ℝ × ℝ ↦ |partialT T j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) := by
  have hux : ∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ u x t) := fun t ↦
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hut : ∀ x : ℝ, ContDiff ℝ 4 (fun t ↦ u x t) := fun x ↦
    hu.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t _ ↦ (hux t).contDiffOn, fun x _ ↦ ((hut x).of_le (by norm_num)).contDiffOn, ?_, ?_⟩
  · exact fun j hj ↦ bddAbove_abs_image_rect_of_continuousOn
      ((contDiff_iteratedDeriv_fst hj hu).continuous.continuousOn.congr fun ⟨x, t⟩ hp ↦
        partialX_eq_iteratedDeriv_of_contDiff ((hux t).of_le (by exact_mod_cast hj)) hp.1)
  · intro j hj; rcases lt_trichotomy T 0 with hTneg | rfl | hTpos
    · rw [Set.Icc_eq_empty_of_lt hTneg, Set.prod_empty, Set.image_empty]; exact bddAbove_empty
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact bddAbove_abs_image_rect_of_continuousOn
          (hu.continuous.continuousOn.congr fun ⟨x, t⟩ _ ↦ partialT_zero 0 u x t)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        refine bddAbove_abs_image_rect_of_continuousOn
          ((continuousOn_const (c := (0 : ℝ))).congr fun ⟨x, t⟩ hp ↦ ?_)
        obtain rfl : t = 0 := Set.mem_singleton_iff.mp (by simpa using hp.2)
        dsimp only [Function.uncurry]; rw [partialT_succ, Set.Icc_self]
        exact derivWithin_zero_of_not_accPt (by rw [accPt_principal_iff_nhdsWithin]; simp)
    · have huswap : ContDiff ℝ 4 (Function.swap u).uncurry :=
        hu.comp (contDiff_snd.prodMk contDiff_fst)
      have hcont : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (fun τ ↦ u p.1 τ) p.2) :=
        (contDiff_iteratedDeriv_fst (Nat.le_trans hj (by decide)) huswap).continuous.comp
          (continuous_snd.prodMk continuous_fst)
      exact bddAbove_abs_image_rect_of_continuousOn (hcont.continuousOn.congr fun ⟨x, t⟩ hp ↦
        partialT_eq_iteratedDeriv_of_contDiff hTpos
          ((hut x).of_le (by exact_mod_cast Nat.le_trans hj (by decide))) hp.2)

/-! ### 3. Truncation Error Vectors, Consistency, and Error Recursion -/

/-- Backward-Euler temporal truncation error vector `e_{∂t}(t_{n+1})` on interior grid nodes. -/
noncomputable def timeTruncError (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ) (n : ℕ) : Fin N → ℝ :=
  fun i ↦ (1 / timeStep T M) * (partialT T 1 u (gridPoint N i) (timeNode T M (n + 1)) -
    (u (gridPoint N i) (timeNode T M (n + 1)) - u (gridPoint N i) (timeNode T M n)) / timeStep T M)
/-- Definitional unfolding of `timeTruncError`. -/
theorem timeTruncError_def (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ) (n : ℕ) :
    timeTruncError N T M u n = fun i ↦ (1 / timeStep T M) *
      (partialT T 1 u (gridPoint N i) (timeNode T M (n + 1)) - (u (gridPoint N i)
        (timeNode T M (n + 1)) - u (gridPoint N i) (timeNode T M n)) / timeStep T M) := rfl
@[simp, grind =]
theorem timeTruncError_apply (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin N) :
    timeTruncError N T M u n i = (1 / timeStep T M) *
      (partialT T 1 u (gridPoint N i) (timeNode T M (n + 1)) - (u (gridPoint N i)
        (timeNode T M (n + 1)) - u (gridPoint N i) (timeNode T M n)) / timeStep T M) := rfl

/-- First-order centered spatial truncation error vector `e_{∂x}(t)` with outer boundary `b`. -/
noncomputable def firstSpaceTruncError (N : ℕ) (b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun i ↦ (1 / meshStep N ^ 2) * (partialX 1 u (gridPoint N i) t -
    (centralDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
    (if (i : ℕ) + 1 = N then b / (2 * meshStep N) else 0))
/-- Definitional unfolding of `firstSpaceTruncError`. -/
theorem firstSpaceTruncError_def (N : ℕ) (b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    firstSpaceTruncError N b u t = fun i ↦ (1 / meshStep N ^ 2) *
      (partialX 1 u (gridPoint N i) t - (centralDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
        (if (i : ℕ) + 1 = N then b / (2 * meshStep N) else 0)) := rfl
@[simp, grind =]
theorem firstSpaceTruncError_apply (N : ℕ) (b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (i : Fin N) :
    firstSpaceTruncError N b u t i = (1 / meshStep N ^ 2) *
      (partialX 1 u (gridPoint N i) t - (centralDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
        (if (i : ℕ) + 1 = N then b / (2 * meshStep N) else 0)) := rfl

/-- Second-order centered spatial truncation error vector `e_{∂²x}(t)` with outer boundary `b`. -/
noncomputable def secondSpaceTruncError (N : ℕ) (b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun i ↦ (1 / meshStep N ^ 2) * (partialX 2 u (gridPoint N i) t +
    (secondDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
    (if (i : ℕ) + 1 = N then b / meshStep N ^ 2 else 0))
/-- Definitional unfolding of `secondSpaceTruncError`. -/
theorem secondSpaceTruncError_def (N : ℕ) (b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    secondSpaceTruncError N b u t = fun i ↦ (1 / meshStep N ^ 2) *
      (partialX 2 u (gridPoint N i) t + (secondDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
        (if (i : ℕ) + 1 = N then b / meshStep N ^ 2 else 0)) := rfl
@[simp, grind =]
theorem secondSpaceTruncError_apply (N : ℕ) (b : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (i : Fin N) :
    secondSpaceTruncError N b u t i = (1 / meshStep N ^ 2) *
      (partialX 2 u (gridPoint N i) t + (secondDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
        (if (i : ℕ) + 1 = N then b / meshStep N ^ 2 else 0)) := rfl

/-- Grid discretization error vector `e^n = u(t_n) - u^n` on interior nodes `Fin N` at step `n`. -/
noncomputable def discretizationError (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) : Fin N → ℝ :=
  gridRestrict N (fun x ↦ u x (timeNode T M n)) - uSeq n
/-- Definitional unfolding of `discretizationError`. -/
theorem discretizationError_def (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) : discretizationError N T M u uSeq n =
      gridRestrict N (fun x ↦ u x (timeNode T M n)) - uSeq n := rfl
@[simp, grind =]
theorem discretizationError_apply (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) (i : Fin N) :
    discretizationError N T M u uSeq n i = u (gridPoint N i) (timeNode T M n) - uSeq n i := rfl
/-- Initial discretization error `e^0 = 0` for an inhomogeneous discrete HMHF solution when
`u(·, 0) = u₀` on `[0, 1]`. -/
theorem discretizationError_zero_of_isInhomogeneousDiscreteHMHFSolution {N M : ℕ} {T b : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq)
    (hu0 : ∀ x ∈ Set.Icc 0 1, u x 0 = u₀ x) : discretizationError N T M u uSeq 0 = 0 := by
  have hinit := ((isInhomogeneousDiscreteHMHFSolution_def N M T b u₀ uSeq).mp hsol).1
  ext i; rw [discretizationError_apply, timeNode_zero, hinit, gridRestrict_apply,
    hu0 (gridPoint N i) ⟨(gridPoint_pos N i).le, gridPoint_le_one N i⟩, sub_self, Pi.zero_apply]
/-- Initial discretization error `e^0 = 0` for a homogeneous discrete HMHF solution when
`u(·, 0) = u₀` on `[0, 1]`. -/
theorem discretizationError_zero_of_isDiscreteHMHFSolution {N M : ℕ} {T : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) (hu0 : ∀ x ∈ Set.Icc 0 1, u x 0 = u₀ x) :
    discretizationError N T M u uSeq 0 = 0 :=
  discretizationError_zero_of_isInhomogeneousDiscreteHMHFSolution
    ((isInhomogeneousDiscreteHMHFSolution_zero_iff N M T u₀ uSeq).mpr hsol) hu0

/-- Exact consistency identity for classical solutions of the inhomogeneous radially symmetric
HMHF PDE with outer boundary datum `b`. -/
theorem inhomog_consistency_eq (N : ℕ) {T b : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) {M n : ℕ} (hM : 0 < M) (hn : n < M) :
    (1 / timeStep T M) • (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))) =
      -(radialLinearMatrix N *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) -
        (nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) *
            gridDiagPow N (-2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) +
        inhomogBoundaryRhs N b - timeStep T M • timeTruncError N T M u n +
        meshStep N ^ 2 • secondSpaceTruncError N b u (timeNode T M (n + 1)) + meshStep N ^ 2 •
          (gridDiagPow N (-1) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1))) := by
  rw [isInhomogeneousRadialHMHFSolution_def] at hu; rcases hu with ⟨hT, -, -, -, -, -, -, -, hpde⟩
  have hdt : timeStep T M ≠ 0 := (timeStep_pos hT hM).ne'
  have hh : meshStep N ≠ 0 := meshStep_ne_zero N
  let u₁ : Fin N → ℝ := gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))
  ext i; set x_i : ℝ := gridPoint N i; set t₁ : ℝ := timeNode T M (n + 1)
  have hxi_pos : 0 < x_i := gridPoint_pos N i
  have hpde_i := hpde x_i ⟨hxi_pos, gridPoint_le_one N i⟩ t₁
    (timeNode_mem_Icc hT.le hM (Nat.succ_le_of_lt hn))
  have hnonlin : ((nonlinDiagMatrix u₁ * gridDiagPow N (-2)) *ᵥ u₁) i =
      Real.sin (2 * u x_i t₁) / (2 * x_i ^ 2) := by
    dsimp [u₁, x_i, t₁]
    rw [nonlinDiagMatrix_def, gridDiagPow_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
      gridRestrict_apply, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxi_pos.le,
      Real.rpow_natCast, show hmhfNonlinFactor (u x_i t₁) * (x_i ^ 2)⁻¹ * u x_i t₁ =
        (hmhfNonlinFactor (u x_i t₁) * u x_i t₁) / x_i ^ 2 by ring, hmhfNonlinFactor_mul]; ring
  have hlin : (radialLinearMatrix N *ᵥ u₁) i =
      (secondDiffMatrix N *ᵥ u₁) i - x_i⁻¹ * (centralDiffMatrix N *ᵥ u₁) i := by
    rw [radialLinearMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec,
      ← gridDiagPow_neg_one, gridDiagPow_mulVec_apply, Real.rpow_neg_one]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
    gridRestrict_apply, gridDiagPow_mulVec_apply, Real.rpow_neg_one, timeTruncError_apply,
    secondSpaceTruncError_apply, firstSpaceTruncError_apply]
  change 1 / timeStep T M * (u x_i t₁ - u x_i (timeNode T M n)) = _
  rw [show gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) = u₁ from rfl,
    show gridPoint N i = x_i from rfl, show timeNode T M (n + 1) = t₁ from rfl,
    hlin, hnonlin, hpde_i, inhomogBoundaryRhs_def]; dsimp only
  by_cases hiN : (i : ℕ) + 1 = N
  · simp only [hiN, ↓reduceIte]; have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [x_i]; rw [gridPoint_def N i, show ((i : ℕ) : ℝ) + 1 = (N : ℝ) by exact_mod_cast hiN]
    field_simp [hdt, hh, hN_ne]; ring
  · simp only [hiN, ↓reduceIte]; field_simp [hdt, hh, hxi_pos.ne']; ring

/-- Exact consistency identity for classical solutions of the homogeneous radially symmetric
HMHF PDE. -/
theorem consistency_eq (N : ℕ) {T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsRadialHMHFSolution T u₀ u) {M n : ℕ} (hM : 0 < M) (hn : n < M) :
    (1 / timeStep T M) • (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))) =
      -(radialLinearMatrix N *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) -
        (nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) *
            gridDiagPow N (-2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        timeStep T M • timeTruncError N T M u n +
        meshStep N ^ 2 • secondSpaceTruncError N 0 u (timeNode T M (n + 1)) + meshStep N ^ 2 •
          (gridDiagPow N (-1) *ᵥ firstSpaceTruncError N 0 u (timeNode T M (n + 1))) := by
  have h := inhomog_consistency_eq N ((isRadialHMHFSolution_def T u₀ u).mp hu) hM hn
  rwa [inhomogBoundaryRhs_zero, add_zero] at h

/-- Exact error propagation recursion for `discretizationError` under inhomogeneous outer boundary
datum `b`, in which `inhomogBoundaryRhs N b` cancels identically. -/
theorem discretizationError_step_eq_of_isInhomogeneous (N : ℕ) {T b : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) {M : ℕ}
    {uSeq : ℕ → Fin N → ℝ} (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq) {n : ℕ}
    (hM : 0 < M) (hn : n < M) :
    (1 / timeStep T M) •
        (discretizationError N T M u uSeq (n + 1) - discretizationError N T M u uSeq n) =
      -(radialLinearMatrix N *ᵥ discretizationError N T M u uSeq (n + 1)) -
        ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) *
              gridDiagPow N (-2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
          (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ uSeq (n + 1)) -
        timeStep T M • timeTruncError N T M u n +
        meshStep N ^ 2 • secondSpaceTruncError N b u (timeNode T M (n + 1)) + meshStep N ^ 2 •
          (gridDiagPow N (-1) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1))) := by
  have hcont := inhomog_consistency_eq N hu hM hn
  have hdisc := ((isInhomogeneousDiscreteHMHFSolution_def N M T b u₀ uSeq).mp hsol).2 n hn
  rw [isInhomogeneousDiscreteHMHFStep_def] at hdisc
  ext i; have hi := congrFun (congrArg₂ (· - ·) hcont hdisc) i
  simp only [discretizationError_def, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- Exact error propagation recursion for `discretizationError` in the homogeneous semi-implicit
Euler discretization. -/
theorem discretizationError_step_eq (N : ℕ) {T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsRadialHMHFSolution T u₀ u) {M : ℕ} {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hM : 0 < M) (hn : n < M) :
    (1 / timeStep T M) •
        (discretizationError N T M u uSeq (n + 1) - discretizationError N T M u uSeq n) =
      -(radialLinearMatrix N *ᵥ discretizationError N T M u uSeq (n + 1)) -
        ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) *
              gridDiagPow N (-2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
          (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ uSeq (n + 1)) -
        timeStep T M • timeTruncError N T M u n +
        meshStep N ^ 2 • secondSpaceTruncError N 0 u (timeNode T M (n + 1)) + meshStep N ^ 2 •
          (gridDiagPow N (-1) *ᵥ firstSpaceTruncError N 0 u (timeNode T M (n + 1))) :=
  discretizationError_step_eq_of_isInhomogeneous N ((isRadialHMHFSolution_def T u₀ u).mp hu)
    ((isInhomogeneousDiscreteHMHFSolution_zero_iff N M T u₀ uSeq).mpr hsol) hM hn

/-! ### 4. Taylor Remainder Norm Bounds, Slope Estimates, and Discrete Sums -/

private lemma exists_lagrange_remainder_on_Icc {a b : ℝ} (hab : a < b) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b)) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hne : x₀ ≠ x) :
    ∃ ξ ∈ Set.Ioo a b, f x - ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDerivWithin k f (Set.Icc a b) x₀ =
      iteratedDerivWithin (n + 1) f (Set.Icc a b) ξ * (x - x₀) ^ (n + 1) / (n + 1)! := by
  have hsub : Set.uIcc x₀ x ⊆ Set.Icc a b := (convex_Icc a b).ordConnected.uIcc_subset hx₀ hx
  have hu : UniqueDiffOn ℝ (Set.uIcc x₀ x) := uniqueDiffOn_uIcc hne
  have hab_ud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨ξ, hξ_uIoo, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hf.mono hsub)
  have hξ_Ioo : ξ ∈ Set.Ioo a b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.uIoo_of_lt hlt] at hξ_uIoo; exact ⟨hx₀.1.trans_lt hξ_uIoo.1, hξ_uIoo.2.trans_le hx.2⟩
    · rw [Set.uIoo_of_gt hgt] at hξ_uIoo; exact ⟨hx.1.trans_lt hξ_uIoo.1, hξ_uIoo.2.trans_le hx₀.2⟩
  have hpoly : taylorWithinEval f n (Set.uIcc x₀ x) x₀ x = ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDerivWithin k f (Set.Icc a b) x₀ := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_subset hsub hu hab_ud
        (hf.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) Set.left_mem_uIcc]
  exact ⟨ξ, hξ_Ioo, by
    rwa [hpoly, ← iteratedDerivWithin_eq_iteratedDeriv hab_ud
      (hf.contDiffAt (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)) ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩] at hrem⟩

private lemma sum_superdiag_gridRestrict_eq (N : ℕ) {b : ℝ} {g : ℝ → ℝ} (hg1 : g 1 = b)
    (i : Fin N) : (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then g (gridPoint N j) else 0) +
      (if (i : ℕ) + 1 = N then b else 0) = g (gridPoint N i + meshStep N) := by
  by_cases hlt : (i : ℕ) + 1 < N
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩
      (fun j _ hj ↦ by simp [show (i : ℕ) + 1 ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, add_zero, gridPoint_def, Nat.cast_add, Nat.cast_one]
    ring_nf
  · have heqN : (i : ℕ) + 1 = N := by omega
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [show (i : ℕ) + 1 ≠ (j : ℕ) by omega]]
    simp only [heqN, ↓reduceIte, zero_add]
    rw [show gridPoint N i + meshStep N = 1 by
      rw [gridPoint_def, show ((i : ℕ) + 1 : ℝ) = (N : ℝ) by exact_mod_cast heqN,
        show (N : ℝ) * meshStep N + meshStep N = ((N : ℝ) + 1) * meshStep N by ring,
        nat_add_one_mul_meshStep], hg1]
private lemma sum_subdiag_gridRestrict_eq (N : ℕ) {g : ℝ → ℝ} (hg0 : g 0 = 0) (i : Fin N) :
    (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then g (gridPoint N j) else 0) =
      g (gridPoint N i - meshStep N) := by
  by_cases hpos : 0 < (i : ℕ)
  · let prev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single prev (fun j _ hj ↦ by
        simp [show (j : ℕ) + 1 ≠ (i : ℕ) from fun h ↦ hj (by ext; simp [prev]; omega)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have heq : (prev : ℕ) + 1 = (i : ℕ) := by simp [prev]; omega
    simp [heq, show gridPoint N prev = gridPoint N i - meshStep N by
      rw [gridPoint_def, gridPoint_def, show ((prev : ℕ) + 1 : ℝ) = (i : ℕ) by exact_mod_cast heq]
      ring]
  · have hi0 : (i : ℕ) = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) + 1 ≠ (i : ℕ) by omega],
      show gridPoint N i - meshStep N = 0 by rw [gridPoint_def, hi0]; ring, hg0]
private lemma centralDiffMatrix_mulVec_gridRestrict_eq (N : ℕ) {b : ℝ} {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hg1 : g 1 = b) (i : Fin N) :
    (centralDiffMatrix N *ᵥ gridRestrict N g) i +
        (if (i : ℕ) + 1 = N then b / (2 * meshStep N) else 0) =
      (g (gridPoint N i + meshStep N) - g (gridPoint N i - meshStep N)) / (2 * meshStep N) := by
  have hh0 : meshStep N ≠ 0 := meshStep_ne_zero N
  have hh : 2 * meshStep N ≠ 0 := mul_ne_zero two_ne_zero hh0
  have hmul : (centralDiffMatrix N *ᵥ gridRestrict N g) i * (2 * meshStep N) =
      (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then g (gridPoint N j) else 0) -
        (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then g (gridPoint N j) else 0) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [centralDiffMatrix_apply, gridRestrict_apply]; split_ifs <;> try omega
    all_goals field_simp [hh0]; ring
  rw [eq_div_iff hh, add_mul, hmul, show (if (i : ℕ) + 1 = N then b / (2 * meshStep N) else 0) *
      (2 * meshStep N) = if (i : ℕ) + 1 = N then b else 0 by
      split_ifs <;> simp [div_mul_cancel₀ _ hh],
    ← sum_subdiag_gridRestrict_eq N hg0 i, ← sum_superdiag_gridRestrict_eq N hg1 i]; ring
private lemma secondDiffMatrix_mulVec_gridRestrict_eq (N : ℕ) {b : ℝ} {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hg1 : g 1 = b) (i : Fin N) :
    -(secondDiffMatrix N *ᵥ gridRestrict N g) i +
        (if (i : ℕ) + 1 = N then b / meshStep N ^ 2 else 0) =
      (g (gridPoint N i + meshStep N) - 2 * g (gridPoint N i) +
        g (gridPoint N i - meshStep N)) / meshStep N ^ 2 := by
  have hh0 : meshStep N ≠ 0 := meshStep_ne_zero N
  have hh2 : meshStep N ^ 2 ≠ 0 := pow_ne_zero 2 hh0
  have hdiag : (∑ j : Fin N, if i = j then 2 * g (gridPoint N j) else 0) =
      2 * g (gridPoint N i) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hmul : (secondDiffMatrix N *ᵥ gridRestrict N g) i * meshStep N ^ 2 =
      2 * g (gridPoint N i) -
        (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then g (gridPoint N j) else 0) -
        (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then g (gridPoint N j) else 0) := by
    rw [← hdiag, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [secondDiffMatrix_apply, gridRestrict_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, show ¬ ((i : ℕ) + 1 = (i : ℕ)) by omega]
      field_simp [hh0]; ring
    · simp only [hij, ↓reduceIte]; split_ifs with h0 <;> try omega
      · rcases h0 with h0 | h0 <;> [skip; omega]; field_simp [hh0]; ring
      · rcases h0 with h0 | h0 <;> [omega; skip]; field_simp [hh0]; ring
      · ring
  rw [eq_div_iff hh2, add_mul, neg_mul, hmul,
    show (if (i : ℕ) + 1 = N then b / meshStep N ^ 2 else 0) * meshStep N ^ 2 =
      if (i : ℕ) + 1 = N then b else 0 by split_ifs <;> simp [div_mul_cancel₀ _ hh2],
    ← sum_subdiag_gridRestrict_eq N hg0 i, ← sum_superdiag_gridRestrict_eq N hg1 i]; ring

private lemma gridPoint_sub_meshStep_mem_Icc (N : ℕ) (i : Fin N) :
    gridPoint N i - meshStep N ∈ Set.Icc 0 1 := by
  rw [show gridPoint N i - meshStep N = (i : ℝ) * meshStep N by rw [gridPoint_def]; ring]
  have hi : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show (i : ℕ) ≤ N + 1 by omega)
  exact ⟨mul_nonneg (Nat.cast_nonneg i) (meshStep_pos N).le,
    (mul_le_mul_of_nonneg_right hi (meshStep_pos N).le).trans_eq (nat_add_one_mul_meshStep N)⟩
private lemma gridPoint_add_meshStep_mem_Icc (N : ℕ) (i : Fin N) :
    gridPoint N i + meshStep N ∈ Set.Icc 0 1 := by
  rw [show gridPoint N i + meshStep N = ((i : ℕ) + 2 : ℝ) * meshStep N by rw [gridPoint_def]; ring]
  have hi : ((i : ℕ) + 2 : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast (show (i : ℕ) + 2 ≤ N + 1 by omega)
  exact ⟨mul_nonneg (by positivity) (meshStep_pos N).le,
    (mul_le_mul_of_nonneg_right hi (meshStep_pos N).le).trans_eq (nat_add_one_mul_meshStep N)⟩

/-- Maximum-norm bound `‖timeTruncError N T M u n‖ ≤ (1 / 2) * partialTSupNorm 2 T u` for backward
Euler temporal discretization. -/
theorem norm_timeTruncError_le (N : ℕ) {T : ℝ} (hT : 0 < T) {M n : ℕ} (hM : 0 < M) (hn : n < M)
    {u : ℝ → ℝ → ℝ} (hu : ∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialT T 2 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :
    ‖timeTruncError N T M u n‖ ≤ (1 / 2) * partialTSupNorm 2 T u := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (partialTSupNorm_nonneg 2 T u))).mpr
    fun i ↦ ?_
  rw [Real.norm_eq_abs, timeTruncError_apply]
  set x_i : ℝ := gridPoint N i; set dt : ℝ := timeStep T M
  set t₁ : ℝ := timeNode T M (n + 1); set t₀ : ℝ := timeNode T M n
  have hx_i : x_i ∈ Set.Icc 0 1 := ⟨(gridPoint_pos N i).le, gridPoint_le_one N i⟩
  have hdt_pos : 0 < dt := timeStep_pos hT hM
  obtain ⟨ξ, hξ, hrem⟩ := exists_lagrange_remainder_on_Icc hT (n := 1) (hu x_i hx_i)
    (timeNode_mem_Icc hT.le hM (Nat.succ_le_of_lt hn)) (timeNode_mem_Icc hT.le hM hn.le)
    (by dsimp [t₁, t₀, dt]; rw [timeNode_succ]; linarith)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_mul,
    iteratedDerivWithin_zero, iteratedDerivWithin_one] at hrem
  rw [← partialT_one, ← partialT_def,
    show t₀ - t₁ = -dt by dsimp [t₁, t₀, dt]; rw [timeNode_succ]; ring] at hrem
  have hrem' : u x_i t₀ - (u x_i t₁ + -dt * partialT T 1 u x_i t₁) =
      partialT T 2 u x_i ξ * (-dt) ^ 2 / 2 := by simpa using hrem
  rw [show (1 / dt) * (partialT T 1 u x_i t₁ - (u x_i t₁ - u x_i t₀) / dt) =
      (1 / 2) * partialT T 2 u x_i ξ by field_simp [hdt_pos.ne'] at hrem' ⊢; linarith,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left
    (abs_partialT_le_partialTSupNorm hbdd hx_i ⟨hξ.1.le, hξ.2.le⟩) (by norm_num)

private lemma taylor_step_deg2 {u : ℝ → ℝ → ℝ} {t x₀ δ : ℝ} (hδ : δ ≠ 0)
    (hu : ContDiffOn ℝ 3 (fun x ↦ u x t) (Set.Icc 0 1)) (hx₀ : x₀ ∈ Set.Icc 0 1)
    (hx : x₀ + δ ∈ Set.Icc 0 1) : ∃ ξ ∈ Set.Ioo 0 1, u (x₀ + δ) t -
      (u x₀ t + δ * partialX 1 u x₀ t + 2⁻¹ * δ ^ 2 * partialX 2 u x₀ t) =
      partialX 3 u ξ t * δ ^ 3 / 6 := by
  obtain ⟨ξ, hξ, hrem⟩ := exists_lagrange_remainder_on_Icc zero_lt_one (n := 2) hu hx₀ hx
    (fun h ↦ hδ (by linarith))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, one_mul, iteratedDerivWithin_zero, iteratedDerivWithin_one] at hrem
  rw [show ((2 + 1)! : ℝ) = 6 by norm_num [Nat.factorial], show x₀ + δ - x₀ = δ by ring,
    ← partialX_one, ← partialX_def, ← partialX_def] at hrem; exact ⟨ξ, hξ, hrem⟩
private lemma taylor_step_deg3 {u : ℝ → ℝ → ℝ} {t x₀ δ : ℝ} (hδ : δ ≠ 0)
    (hu : ContDiffOn ℝ 4 (fun x ↦ u x t) (Set.Icc 0 1)) (hx₀ : x₀ ∈ Set.Icc 0 1)
    (hx : x₀ + δ ∈ Set.Icc 0 1) : ∃ η ∈ Set.Ioo 0 1, u (x₀ + δ) t -
      (u x₀ t + δ * partialX 1 u x₀ t + 2⁻¹ * δ ^ 2 * partialX 2 u x₀ t +
        6⁻¹ * δ ^ 3 * partialX 3 u x₀ t) = partialX 4 u η t * δ ^ 4 / 24 := by
  obtain ⟨η, hη, hrem⟩ := exists_lagrange_remainder_on_Icc zero_lt_one (n := 3) hu hx₀ hx
    (fun h ↦ hδ (by linarith))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, one_mul, iteratedDerivWithin_zero, iteratedDerivWithin_one] at hrem
  rw [show (3! : ℝ) = 6 by norm_num [Nat.factorial],
    show ((3 + 1)! : ℝ) = 24 by norm_num [Nat.factorial], show x₀ + δ - x₀ = δ by ring,
    ← partialX_one, ← partialX_def, ← partialX_def, ← partialX_def] at hrem; exact ⟨η, hη, hrem⟩

/-- Maximum-norm bound `‖firstSpaceTruncError N b u t‖ ≤ (1 / 6) * partialXSupNorm 3 T u` for
centered first-derivative spatial discretization. -/
theorem norm_firstSpaceTruncError_le (N : ℕ) {T b t : ℝ} (ht : t ∈ Set.Icc 0 T) {u : ℝ → ℝ → ℝ}
    (hu0 : u 0 t = 0) (hu1 : u 1 t = b) (hu : ContDiffOn ℝ 3 (fun x ↦ u x t) (Set.Icc 0 1))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialX 3 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :
    ‖firstSpaceTruncError N b u t‖ ≤ (1 / 6) * partialXSupNorm 3 T u := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (partialXSupNorm_nonneg 3 T u))).mpr
    fun i ↦ ?_
  let x_i : ℝ := gridPoint N i; let h : ℝ := meshStep N
  have hsten := centralDiffMatrix_mulVec_gridRestrict_eq N (g := fun x ↦ u x t) hu0 hu1 i
  have hh_ne : h ≠ 0 := meshStep_ne_zero N
  have hx_i : x_i ∈ Set.Icc 0 1 := ⟨(gridPoint_pos N i).le, gridPoint_le_one N i⟩
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_step_deg2 hh_ne hu hx_i (gridPoint_add_meshStep_mem_Icc N i)
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_step_deg2 (neg_ne_zero.mpr hh_ne) hu hx_i
    (by simpa [sub_eq_add_neg] using gridPoint_sub_meshStep_mem_Icc N i)
  rw [← sub_eq_add_neg, show (-h) ^ 2 = h ^ 2 by ring, show (-h) ^ 3 = -(h ^ 3) by ring] at hrem₂
  have hval : firstSpaceTruncError N b u t i = -(partialX 3 u ξ₁ t + partialX 3 u ξ₂ t) / 12 := by
    rw [firstSpaceTruncError_apply, show partialX 1 u x_i t -
      (centralDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
      (if (i : ℕ) + 1 = N then b / (2 * h) else 0) =
      partialX 1 u x_i t - (u (x_i + h) t - u (x_i - h) t) / (2 * h) by linarith [hsten]]
    change (1 / h ^ 2) * _ = _; field_simp [hh_ne] at hrem₁ hrem₂ ⊢; linarith
  rw [Real.norm_eq_abs, hval, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  linarith [abs_partialX_le_partialXSupNorm hbdd ⟨hξ₁.1.le, hξ₁.2.le⟩ ht,
    abs_partialX_le_partialXSupNorm hbdd ⟨hξ₂.1.le, hξ₂.2.le⟩ ht,
    abs_add_le (partialX 3 u ξ₁ t) (partialX 3 u ξ₂ t)]

/-- Maximum-norm bound `‖secondSpaceTruncError N b u t‖ ≤ (1 / 12) * partialXSupNorm 4 T u` for
centered second-derivative spatial discretization. -/
theorem norm_secondSpaceTruncError_le (N : ℕ) {T b t : ℝ} (ht : t ∈ Set.Icc 0 T) {u : ℝ → ℝ → ℝ}
    (hu0 : u 0 t = 0) (hu1 : u 1 t = b) (hu : ContDiffOn ℝ 4 (fun x ↦ u x t) (Set.Icc 0 1))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialX 4 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :
    ‖secondSpaceTruncError N b u t‖ ≤ (1 / 12) * partialXSupNorm 4 T u := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (partialXSupNorm_nonneg 4 T u))).mpr
    fun i ↦ ?_
  let x_i : ℝ := gridPoint N i; let h : ℝ := meshStep N
  have hsten := secondDiffMatrix_mulVec_gridRestrict_eq N (g := fun x ↦ u x t) hu0 hu1 i
  have hh_ne : h ≠ 0 := meshStep_ne_zero N
  have hx_i : x_i ∈ Set.Icc 0 1 := ⟨(gridPoint_pos N i).le, gridPoint_le_one N i⟩
  obtain ⟨η₁, hη₁, hrem₁⟩ := taylor_step_deg3 hh_ne hu hx_i (gridPoint_add_meshStep_mem_Icc N i)
  obtain ⟨η₂, hη₂, hrem₂⟩ := taylor_step_deg3 (neg_ne_zero.mpr hh_ne) hu hx_i
    (by simpa [sub_eq_add_neg] using gridPoint_sub_meshStep_mem_Icc N i)
  rw [← sub_eq_add_neg, show (-h) ^ 2 = h ^ 2 by ring, show (-h) ^ 3 = -(h ^ 3) by ring,
    show (-h) ^ 4 = h ^ 4 by ring] at hrem₂
  have hval : secondSpaceTruncError N b u t i = -(partialX 4 u η₁ t + partialX 4 u η₂ t) / 24 := by
    rw [secondSpaceTruncError_apply, show partialX 2 u x_i t +
      (secondDiffMatrix N *ᵥ gridRestrict N (fun x ↦ u x t)) i -
      (if (i : ℕ) + 1 = N then b / h ^ 2 else 0) =
      partialX 2 u x_i t - (u (x_i + h) t - 2 * u x_i t + u (x_i - h) t) / h ^ 2 by
      linarith [hsten]]
    change (1 / h ^ 2) * _ = _; field_simp [hh_ne] at hrem₁ hrem₂ ⊢; linarith
  rw [Real.norm_eq_abs, hval, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  linarith [abs_partialX_le_partialXSupNorm hbdd ⟨hη₁.1.le, hη₁.2.le⟩ ht,
    abs_partialX_le_partialXSupNorm hbdd ⟨hη₂.1.le, hη₂.2.le⟩ ht,
    abs_add_le (partialX 4 u η₁ t) (partialX 4 u η₂ t)]

/-- Uniform initial slope bound `‖D^(-α) *ᵥ u₀‖ ≤ supNormIcc (derivWithin u₀ (Set.Icc 0 1))` for
`C^1` profiles `u₀` on `[0, 1]` vanishing at `0` and all `α ∈ [0, 1]`. -/
theorem norm_gridDiagPow_neg_gridRestrict_le_supNormIcc_derivWithin (N : ℕ) {u₀ : ℝ → ℝ}
    (hu₀0 : u₀ 0 = 0) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 1)) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ ≤ supNormIcc (derivWithin u₀ (Set.Icc 0 1)) := by
  have hu₀'_cont : ContinuousOn (derivWithin u₀ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    simpa [iteratedDerivWithin_one] using
      hu₀.continuousOn_iteratedDerivWithin (m := 1) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have hbdd := bddAbove_abs_image_Icc_of_continuousOn hu₀'_cont
  refine (pi_norm_le_iff_of_nonneg (supNormIcc_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, gridRestrict_apply, abs_mul]
  set x_i : ℝ := gridPoint N i
  have hxi_pos : 0 < x_i := gridPoint_pos N i; have hxi_le : x_i ≤ 1 := gridPoint_le_one N i
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment (hu₀.differentiableOn one_ne_zero)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_supNormIcc hbdd ⟨hy.1, hy.2.le⟩) x_i ⟨hxi_pos.le, hxi_le⟩
  rw [hu₀0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  have hrpow_pos : 0 < x_i ^ (-α) := Real.rpow_pos_of_pos hxi_pos (-α)
  rw [abs_of_pos hrpow_pos]
  have hrpow_mul : x_i ^ (-α) * x_i ≤ 1 := by
    nth_rw 2 [← Real.rpow_one x_i]; rw [← Real.rpow_add hxi_pos (-α) 1]
    exact (Real.rpow_le_rpow hxi_pos.le hxi_le (by linarith [hα.2])).trans_eq (Real.one_rpow _)
  nlinarith [mul_le_mul_of_nonneg_left hmv hrpow_pos.le,
    supNormIcc_nonneg (derivWithin u₀ (Set.Icc 0 1))]

/-- Uniform weighted spatial slope bound `‖D^(-α) *ᵥ u(·, t)‖ ≤ partialXSupNorm 1 T u` for all
`α ∈ [0, 1]` and `t ∈ [0, T]` when `u(0, t) = 0`. -/
theorem norm_gridDiagPow_neg_gridRestrict_le (N : ℕ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {u : ℝ → ℝ → ℝ} (hu0 : u 0 t = 0) (hu : ContDiffOn ℝ 1 (fun x ↦ u x t) (Set.Icc 0 1))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialX 1 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)))
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ‖gridDiagPow N (-α) *ᵥ gridRestrict N (fun x ↦ u x t)‖ ≤ partialXSupNorm 1 T u := by
  have hu'_cont : ContinuousOn (derivWithin (fun x ↦ u x t) (Set.Icc 0 1)) (Set.Icc 0 1) := by
    simpa [iteratedDerivWithin_one] using
      hu.continuousOn_iteratedDerivWithin (m := 1) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  refine (norm_gridDiagPow_neg_gridRestrict_le_supNormIcc_derivWithin N hu0 hu hα).trans ?_
  rw [supNormIcc_le_iff (bddAbove_abs_image_Icc_of_continuousOn hu'_cont)]
  intro x hx; rw [← partialX_one]; exact abs_partialX_le_partialXSupNorm hbdd hx ht
/-- Inverse-radius slope bound `‖D⁻¹ *ᵥ u(·, t)‖ ≤ partialXSupNorm 1 T u` when `u(0, t) = 0`. -/
theorem norm_gridDiagPow_neg_one_gridRestrict_le (N : ℕ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {u : ℝ → ℝ → ℝ} (hu0 : u 0 t = 0) (hu : ContDiffOn ℝ 1 (fun x ↦ u x t) (Set.Icc 0 1))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialX 1 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :
    ‖gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x t)‖ ≤ partialXSupNorm 1 T u :=
  norm_gridDiagPow_neg_gridRestrict_le N ht hu0 hu hbdd ⟨zero_le_one, le_rfl⟩

/-- Temporal increment bound `‖u(t_{n+1}) - u(t_n)‖ ≤ Δt * partialTSupNorm 1 T u` on grid nodes. -/
theorem norm_gridRestrict_timeNode_succ_sub_le (N : ℕ) {T : ℝ} (hT : 0 < T) {M n : ℕ}
    (hM : 0 < M) (hn : n < M) {u : ℝ → ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 1 (fun t ↦ u x t) (Set.Icc 0 T))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialT T 1 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :
    ‖gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))‖ ≤
      timeStep T M * partialTSupNorm 1 T u := by
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hdt_pos.le (partialTSupNorm_nonneg 1 T u))).mpr
    fun i ↦ ?_
  rw [Pi.sub_apply, gridRestrict_apply, gridRestrict_apply]
  set x_i : ℝ := gridPoint N i; set t₀ : ℝ := timeNode T M n; set t₁ : ℝ := timeNode T M (n + 1)
  have hx_i : x_i ∈ Set.Icc 0 1 := ⟨(gridPoint_pos N i).le, gridPoint_le_one N i⟩
  have hsub_set : Set.Icc t₀ t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc
    (timeNode_mem_Icc hT.le hM hn.le).1 (timeNode_mem_Icc hT.le hM (Nat.succ_le_of_lt hn)).2
  have ht_le : t₀ ≤ t₁ := by dsimp [t₀, t₁]; rw [timeNode_succ]; linarith
  have hd : ∀ τ ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun s ↦ u x_i s) (derivWithin (fun s ↦ u x_i s) (Set.Icc 0 T) τ)
        (Set.Icc t₀ t₁) τ := fun τ hτ ↦
    ((hu x_i hx_i).differentiableOn one_ne_zero τ (hsub_set hτ)).hasDerivWithinAt.mono hsub_set
  have hb : ∀ τ ∈ Set.Ico t₀ t₁,
      ‖derivWithin (fun s ↦ u x_i s) (Set.Icc 0 T) τ‖ ≤ partialTSupNorm 1 T u := fun τ hτ ↦ by
    rw [Real.norm_eq_abs, ← partialT_one]
    exact abs_partialT_le_partialTSupNorm hbdd hx_i (hsub_set ⟨hτ.1, hτ.2.le⟩)
  exact (norm_image_sub_le_of_norm_deriv_le_segment' hd hb t₁
    (Set.right_mem_Icc.mpr ht_le)).trans_eq (by dsimp [t₀, t₁]; rw [timeNode_succ]; ring)

/-- Discrete singular sum bound `√(h * ∑ i, x_i ^ (2 * (α - 1))) ≤ 1 / √(2 * α - 1)` for
`α ∈ (1 / 2, 1)`. -/
theorem sqrt_meshStep_mul_sum_gridPoint_rpow_le (N : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1) :
    Real.sqrt (meshStep N * ∑ i : Fin N, (gridPoint N i) ^ (2 * (α - 1))) ≤
      1 / Real.sqrt (2 * α - 1) := by
  set q : ℝ := 2 * α - 1
  have hq_pos : 0 < q := by dsimp [q]; linarith [hα.1]
  have hq_lt_one : q < 1 := by dsimp [q]; linarith [hα.2]
  have hterm : ∀ m : ℕ, q * ((m + 1 : ℕ) : ℝ) ^ (q - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q := by
    intro m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, Real.one_rpow,
        Real.zero_rpow hq_pos.ne', sub_zero, mul_one]; exact hq_lt_one.le
    · set a : ℝ := (m : ℝ); have ha_pos : 0 < a := Nat.cast_pos.mpr hm
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
        (fun s : ℝ ↦ q * s ^ (q - 1)) (lt_add_one a)
        (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ha_pos.trans_le hs.1).ne')
        fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hs.1).ne')
      have hc_pos : 0 < c := ha_pos.trans hc.1
      have hrpow_le : (a + 1) ^ (q - 1) ≤ c ^ (q - 1) := by
        rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos (1 - q))
          (Real.rpow_le_rpow hc_pos.le hc.2.le (sub_pos.mpr hq_lt_one).le)
      rw [show ((m + 1 : ℕ) : ℝ) = a + 1 by simp [a]]
      exact (mul_le_mul_of_nonneg_left hrpow_le hq_pos.le).trans_eq
        (by simpa [add_sub_cancel_left] using hslope)
  have hsum_nat : q * ∑ i : Fin N, ((i : ℕ) + 1 : ℝ) ^ (q - 1) ≤ ((N : ℝ) + 1) ^ q := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ ((m : ℝ) + 1) ^ (q - 1)) N, Finset.mul_sum]
    calc
      ∑ m ∈ Finset.range N, q * ((m : ℝ) + 1) ^ (q - 1)
        ≤ ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ q - (m : ℝ) ^ q) :=
          Finset.sum_le_sum fun m _ ↦ by simpa [Nat.cast_add, Nat.cast_one] using hterm m
      _ = (N : ℝ) ^ q := by rw [Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ q) N, Nat.cast_zero,
          Real.zero_rpow hq_pos.ne', sub_zero]
      _ ≤ ((N : ℝ) + 1) ^ q := Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) hq_pos.le
  have hms_pos : 0 < meshStep N := meshStep_pos N
  have hsum_grid : meshStep N * ∑ i : Fin N, (gridPoint N i) ^ (2 * (α - 1)) =
      (meshStep N) ^ q * ∑ i : Fin N, ((i : ℕ) + 1 : ℝ) ^ (q - 1) := by
    rw [show 2 * (α - 1) = q - 1 by dsimp [q]; ring, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gridPoint_def, Real.mul_rpow (by positivity) hms_pos.le,
      show meshStep N * (((i : ℕ) + 1 : ℝ) ^ (q - 1) * (meshStep N) ^ (q - 1)) =
        (meshStep N ^ (1 : ℝ) * meshStep N ^ (q - 1)) * ((i : ℕ) + 1 : ℝ) ^ (q - 1) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hms_pos, show 1 + (q - 1) = q by ring]
  have hprod_le : meshStep N * ∑ i : Fin N, (gridPoint N i) ^ (2 * (α - 1)) ≤ 1 / q := by
    rw [hsum_grid, le_div_iff₀ hq_pos, show (meshStep N) ^ q *
      (∑ i : Fin N, ((i : ℕ) + 1 : ℝ) ^ (q - 1)) * q =
      (meshStep N) ^ q * (q * ∑ i : Fin N, ((i : ℕ) + 1 : ℝ) ^ (q - 1)) by ring]
    exact (mul_le_mul_of_nonneg_left hsum_nat (Real.rpow_nonneg hms_pos.le q)).trans_eq
      (by rw [mul_comm, ← Real.mul_rpow (by positivity) hms_pos.le,
        nat_add_one_mul_meshStep, Real.one_rpow])
  exact (Real.sqrt_le_sqrt hprod_le).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])

/-- Harmonic sum logarithmic bound `∑ i : Fin N, 1 / (i + 1) ≤ (1 / log 2 + 1) * |log h|` for
`0 < N`. -/
theorem sum_inv_succ_le_abs_log_meshStep {N : ℕ} (hN : 0 < N) :
    ∑ i : Fin N, (1 : ℝ) / ((i : ℕ) + 1 : ℝ) ≤ (1 / Real.log 2 + 1) * |Real.log (meshStep N)| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hstep : ∀ j : ℕ, (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤
      Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := fun j ↦ by
    set k : ℝ := ((j + 2 : ℕ) : ℝ); have hk_pos : 0 < k := by positivity
    have hk1_pos : 0 < k - 1 := by
      have : (2 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast (show 2 ≤ j + 2 by omega)
      linarith
    have hlog := Real.log_le_log (div_pos hk1_pos hk_pos)
      (show (k - 1) / k ≤ Real.exp (-(1 / k)) by
        rw [show (k - 1) / k = -(1 / k) + 1 by field_simp [hk_pos.ne']; ring]
        exact Real.add_one_le_exp _)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_exp] at hlog
    rw [show ((j + 1 : ℕ) : ℝ) = k - 1 by dsimp [k]; push_cast; ring]; linarith
  have hsum_le :
      ∑ i : Fin (m + 1), (1 : ℝ) / ((i : ℕ) + 1 : ℝ) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1)) (m + 1),
      Finset.sum_range_succ', Nat.cast_zero, zero_add, div_one]
    have htele : ∑ j ∈ Finset.range m, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ≤
        Real.log ((m + 1 : ℕ) : ℝ) := by
      calc
        ∑ j ∈ Finset.range m, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)
          ≤ ∑ j ∈ Finset.range m, (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ by convert hstep j using 2; push_cast; ring
        _ = Real.log ((m + 1 : ℕ) : ℝ) := by
            simpa [Nat.add_assoc] using
              Finset.sum_range_sub (fun j : ℕ ↦ Real.log ((j + 1 : ℕ) : ℝ)) m
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN1_ge_two : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show 2 ≤ (m + 1) + 1 by omega)
  have habs_log : |Real.log (meshStep (m + 1))| = Real.log (((m + 1 : ℕ) : ℝ) + 1) := by
    rw [meshStep_def, one_div, Real.log_inv, abs_neg]
    exact abs_of_nonneg (hlog2_pos.trans_le (Real.log_le_log two_pos hN1_ge_two)).le
  have hlog_ge : Real.log 2 ≤ |Real.log (meshStep (m + 1))| := by
    rw [habs_log]; exact Real.log_le_log two_pos hN1_ge_two
  have hlog_m_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ |Real.log (meshStep (m + 1))| := by
    rw [habs_log]; exact Real.log_le_log (by positivity) (by linarith)
  linarith [(one_le_div hlog2_pos).mpr hlog_ge, show (1 / Real.log 2) *
    |Real.log (meshStep (m + 1))| = |Real.log (meshStep (m + 1))| / Real.log 2 from
      one_div_mul_eq_div _ _]

/-- Weighted discrete `L²` bound on `D^(-1/2) *ᵥ e_{∂x}(t)` with `|log h|^(1/2)` (`0 < N`). -/
theorem scaledL2Norm_gridDiagPow_neg_half_firstSpaceTruncError_le {N : ℕ} (hN : 0 < N)
    {T b t : ℝ} (ht : t ∈ Set.Icc 0 T) {u : ℝ → ℝ → ℝ} (hu0 : u 0 t = 0) (hu1 : u 1 t = b)
    (hu : ContDiffOn ℝ 3 (fun x ↦ u x t) (Set.Icc 0 1))
    (hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |partialX 3 u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :
    scaledL2Norm (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u t) ≤
      (1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u *
        |Real.log (meshStep N)| ^ (1 / 2 : ℝ) := by
  set e : Fin N → ℝ := firstSpaceTruncError N b u t
  set C₃ : ℝ := (1 / 6) * partialXSupNorm 3 T u
  have hp3_nn : 0 ≤ partialXSupNorm 3 T u := partialXSupNorm_nonneg 3 T u
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (by norm_num) hp3_nn
  have he_norm : ‖e‖ ≤ C₃ := norm_firstSpaceTruncError_le N ht hu0 hu1 hu hbdd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrhs_nn : 0 ≤ (1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u *
      |Real.log (meshStep N)| ^ (1 / 2 : ℝ) := by positivity
  rw [← sq_le_sq₀ (scaledL2Norm_nonneg _) hrhs_nn, scaledL2Norm_sq, dotProduct]
  have hterm_eq : ∀ i : Fin N,
      meshStep N * ((gridDiagPow N (-1 / 2) *ᵥ e) i * (gridDiagPow N (-1 / 2) *ᵥ e) i) =
        ((1 : ℝ) / ((i : ℕ) + 1 : ℝ)) * (e i) ^ 2 := fun i ↦ by
    rw [gridDiagPow_mulVec_apply, show meshStep N * ((gridPoint N i) ^ (-1 / 2 : ℝ) * e i *
        ((gridPoint N i) ^ (-1 / 2 : ℝ) * e i)) =
      meshStep N * (((gridPoint N i) ^ (-1 / 2 : ℝ) * (gridPoint N i) ^ (-1 / 2 : ℝ)) *
        (e i) ^ 2) by ring, ← Real.rpow_add (gridPoint_pos N i),
      show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, gridPoint_def]
    have hh_ne : meshStep N ≠ 0 := meshStep_ne_zero N
    have hi1_ne : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hh_ne, hi1_ne]
  have hsum_le : meshStep N * ∑ i : Fin N,
      (gridDiagPow N (-1 / 2) *ᵥ e) i * (gridDiagPow N (-1 / 2) *ᵥ e) i ≤
      C₃ ^ 2 * ((1 / Real.log 2 + 1) * |Real.log (meshStep N)|) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm_eq i]
    refine ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rw [abs_of_nonneg hC₃_nn]; exact (norm_le_pi_norm e i).trans he_norm))
        (by positivity)).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (sum_inv_succ_le_abs_log_meshStep hN)
        (sq_nonneg C₃)).trans_eq (mul_comm _ _))
  have hsqrt_sq : Real.sqrt (1 / Real.log 2 + 1) ^ 2 = 1 / Real.log 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hrpow_sq : (|Real.log (meshStep N)| ^ (1 / 2 : ℝ)) ^ 2 = |Real.log (meshStep N)| := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _)]
  exact hsum_le.trans_eq (by
    calc C₃ ^ 2 * ((1 / Real.log 2 + 1) * |Real.log (meshStep N)|)
        = C₃ ^ 2 * Real.sqrt (1 / Real.log 2 + 1) ^ 2 *
            (|Real.log (meshStep N)| ^ (1 / 2 : ℝ)) ^ 2 := by rw [hsqrt_sq, hrpow_sq]; ring
      _ = ((1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u *
            |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) ^ 2 := by dsimp [C₃]; ring)

/-! ### 5. Trigonometric Convexity and Quadratic Inequalities -/

private lemma hasDerivAt_sin_sq (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (Real.sin (2 * y)) y :=
  ((Real.hasDerivAt_sin y).pow 2).congr_deriv (by rw [Real.sin_two_mul]; ring)
private lemma hasDerivAt_sin_two_mul (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (2 * Real.cos (2 * y)) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
  exact (((Real.hasDerivAt_sin (2 * y)).comp y hlin).congr_deriv (by ring))

/-- Convexity of `y ↦ sin(y)^2` on `[-(π / 4), π / 4]`. -/
theorem convexOn_sin_sq_Icc :
    ConvexOn ℝ (Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) (fun y : ℝ ↦ Real.sin y ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (by fun_prop)
    (f' := fun y ↦ Real.sin (2 * y)) (f'' := fun y ↦ 2 * Real.cos (2 * y))
    (fun y _ ↦ (hasDerivAt_sin_sq y).hasDerivWithinAt)
    (fun y _ ↦ (hasDerivAt_sin_two_mul y).hasDerivWithinAt) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  linarith [Real.cos_nonneg_of_mem_Icc (x := 2 * y) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
/-- Supporting-tangent inequality `sin(b)^2 - sin(a)^2 ≤ sin(2 * b) * (b - a)` on
`[-(π / 4), π / 4]`. -/
theorem sin_sq_sub_sin_sq_le_sin_two_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4))
    (hb : b ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    Real.sin b ^ 2 - Real.sin a ^ 2 ≤ Real.sin (2 * b) * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hslope := convexOn_sin_sq_Icc.slope_le_of_hasDerivAt ha hb hab (hasDerivAt_sin_sq b)
    rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at hslope
  · simp
  · have hslope := convexOn_sin_sq_Icc.le_slope_of_hasDerivAt hb ha hba (hasDerivAt_sin_sq b)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hba)] at hslope; linarith
/-- Quadratic upper bound `sin(b)^2 - sin(a)^2 - 2 * hmhfNonlinFactor a * b * (b - a) ≤ (b - a)^2`
for all `a, b : ℝ` with `|a| ≤ π / 2`. -/
theorem sin_sq_sub_sin_sq_sub_two_mul_hmhfNonlinFactor_le_sq {a : ℝ} (ha : |a| ≤ Real.pi / 2)
    (b : ℝ) : Real.sin b ^ 2 - Real.sin a ^ 2 - 2 * hmhfNonlinFactor a * b * (b - a) ≤
      (b - a) ^ 2 := by
  let Φ : ℝ → ℝ := fun s ↦
    Real.sin s ^ 2 - Real.sin a ^ 2 - 2 * hmhfNonlinFactor a * s * (s - a) - (s - a) ^ 2
  let Φ' : ℝ → ℝ := fun s ↦ Real.sin (2 * s) - 2 * hmhfNonlinFactor a * (2 * s - a) - 2 * (s - a)
  have hdΦ : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := fun s ↦
    (((hasDerivAt_sin_sq s).sub_const (Real.sin a ^ 2)).sub
      ((((hasDerivAt_id' s).const_mul (2 * hmhfNonlinFactor a)).mul
        ((hasDerivAt_id' s).sub_const a)).congr_deriv (by ring))).sub
      ((((hasDerivAt_id' s).sub_const a).pow 2).congr_deriv (by ring))
  have hdΦ' : ∀ s : ℝ, HasDerivAt Φ' (2 * Real.cos (2 * s) - 4 * hmhfNonlinFactor a - 2) s :=
    fun s ↦ ((hasDerivAt_sin_two_mul s).sub (((((hasDerivAt_id' s).const_mul 2).sub_const
      a).const_mul (2 * hmhfNonlinFactor a)).congr_deriv (by ring))).sub
      ((((hasDerivAt_id' s).sub_const a).const_mul 2).congr_deriv (by ring))
  have hΦ_diff : Differentiable ℝ Φ := fun s ↦ (hdΦ s).differentiableAt
  have hΦ'_anti : Antitone Φ' := antitone_of_deriv_nonpos (fun s ↦ (hdΦ' s).differentiableAt)
    fun s ↦ by rw [(hdΦ' s).deriv]; linarith [Real.cos_le_one (2 * s),
      hmhfNonlinFactor_nonneg_of_abs_le_pi_div_two ha]
  have hΦ'a : Φ' a = 0 := by dsimp [Φ']; linarith [hmhfNonlinFactor_mul a]
  have hΦb_le : Φ b ≤ 0 := by
    rcases le_total a b with hab | hba
    · simpa [Φ] using antitoneOn_of_deriv_nonpos (convex_Ici a) hΦ_diff.continuous.continuousOn
        hΦ_diff.differentiableOn (fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hdΦ s).deriv, ← hΦ'a]; exact hΦ'_anti hs.le)
        (le_rfl : a ∈ Set.Ici a) hab hab
    · simpa [Φ] using monotoneOn_of_deriv_nonneg (convex_Iic a) hΦ_diff.continuous.continuousOn
        hΦ_diff.differentiableOn (fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hdΦ s).deriv, ← hΦ'a]; exact hΦ'_anti hs.le)
        hba (le_rfl : a ∈ Set.Iic a) hba
  dsimp [Φ] at hΦb_le; linarith

end Papers.arxiv_2503_03525
