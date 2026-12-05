module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Yves Bouchet, Thibaut Vidal,
   "Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates",
   arXiv:2510.01461, https://arxiv.org/abs/2510.01461. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01461.PracticalAttacks

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Loss Alignment Properties for Square-Error and Softmax Cross-Entropy Losses

This module formalizes Remark 7 from Pierre-Yves Bouchet and
Thibaut Vidal, *Optimization by Directional Attacks: Solving Problems with Neural Network
Surrogates* (`arXiv:2510.01461`), analyzing the alignment properties of the square-error and softmax
cross-entropy losses in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2510_01461.squareErrorLoss_lt_zero_iff`,
  `Papers.arxiv_2510_01461.inner_pos_of_squareErrorLoss_lt`,
  `Papers.arxiv_2510_01461.half_norm_lt_inner_of_one_le_norm`,
  `Papers.arxiv_2510_01461.squareErrorLoss_unit_target_fin1`,
  `Papers.arxiv_2510_01461.not_isWellSuitedLoss_squareErrorLoss`,
  `Papers.arxiv_2510_01461.not_unit_target_wslp_squareErrorLoss`,
  `Papers.arxiv_2510_01461.squareErrorDescentGoal`,
  `Papers.arxiv_2510_01461.squareErrorBoxConstraint`,
  `Papers.arxiv_2510_01461.isRegularCompositeProblem_squareErrorDescent`,
  `Papers.arxiv_2510_01461.exists_successful_squareErrorAttack_not_ascent_fin2`.
- `Papers.arxiv_2510_01461.crossEntropyLoss_counterexample_fin2`,
  `Papers.arxiv_2510_01461.not_isWellSuitedLoss_crossEntropyLoss_fin2`,
  `Papers.arxiv_2510_01461.projectedCEProfile`,
  `Papers.arxiv_2510_01461.crossEntropyLoss_lineProj_eq_projectedCEProfile`,
  `Papers.arxiv_2510_01461.crossEntropyLoss_zero_lineProj_eq_projectedCEProfile_zero`,
  `Papers.arxiv_2510_01461.convexOn_projectedCEProfile`,
  `Papers.arxiv_2510_01461.projectedCEProfile_one_le`,
  `Papers.arxiv_2510_01461.hasDerivAt_projectedCEProfile`,
  `Papers.arxiv_2510_01461.hasDerivAt_projectedCEProfile_deriv`,
  `Papers.arxiv_2510_01461.projectedCEProfile_secondDeriv_pos_iff`,
  `Papers.arxiv_2510_01461.projectedCEProfile_eq_log_of_const`,
  `Papers.arxiv_2510_01461.strictConvexOn_projectedCEProfile`,
  `Papers.arxiv_2510_01461.projectedCEProfile_one_lt`,
  `Papers.arxiv_2510_01461.pos_of_projectedCEProfile_lt_zero`,
  `Papers.arxiv_2510_01461.inner_pos_of_projected_crossEntropyLoss_lt`.

## Source correspondence

- Remark: `squareErrorLoss_lt_zero_iff`,
  `squareErrorLoss_unit_target_fin1`, `not_isWellSuitedLoss_squareErrorLoss`,
  `not_unit_target_wslp_squareErrorLoss`, `exists_successful_squareErrorAttack_not_ascent_fin2`,
  `not_isWellSuitedLoss_crossEntropyLoss_fin2`, `projectedCEProfile`,
  `strictConvexOn_projectedCEProfile`, `projectedCEProfile_one_lt`,
  `inner_pos_of_projected_crossEntropyLoss_lt`.

## Formalization Notes

In `arXiv:2510.01461` (2026-08-10 source revision), Section 3.2.1 (line 710) and Remark
(`\label{remark:usual_losses_wslp}`, lines 901–910) state that `squareErrorLoss` satisfies the
Well-Suited Loss Property with constant `c = 1 / 2`, deducing `⟪y₁, y₂⟫ > (1 / 2) ‖y₁‖` from
`-2 ⟪y₁, y₂⟫ + ⟪y₁, y₁⟫ < 0`. Because `⟪y₁, y₁⟫ = ‖y₁‖₂²` rather than `‖y₁‖₂`, the algebraic
equivalence actually gives `⟪y₁, y₂⟫ > (1 / 2) ‖y₁‖₂²` (`squareErrorLoss_lt_zero_iff`). For
`‖y₁‖₂ < 1`, `‖y₁‖₂²` is smaller than `‖y₁‖₂`, and `squareErrorLoss` fails `IsWellSuitedLoss` in
every positive dimension (`not_isWellSuitedLoss_squareErrorLoss`), fails the unit-target cone bound
in dimensions `m ≥ 2` (`not_unit_target_wslp_squareErrorLoss`, while holding for unit targets when
`m = 1` via `squareErrorLoss_unit_target_fin1`), and admits arbitrarily small radii on a regular 2D
problem where a successful `squareErrorLoss` attack strictly decreases the objective
(`exists_successful_squareErrorAttack_not_ascent_fin2`).
-/

public section

namespace Papers.arxiv_2510_01461

open scoped InnerProductSpace Topology

/-! ### Square-error and cross-entropy loss alignment and counterexamples -/

section LossAnalysis

/-- Exact algebraic characterization of strict improvement under `squareErrorLoss`:
`squareErrorLoss y₁ y₂ < squareErrorLoss 0 y₂` holds if and only if
`(1 / 2 : ℝ) * ‖y₁‖ ^ 2 < ⟪y₁, y₂⟫_ℝ`. -/
theorem squareErrorLoss_lt_zero_iff {m : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    squareErrorLoss y₁ y₂ < squareErrorLoss 0 y₂ ↔ (1 / 2 : ℝ) * ‖y₁‖ ^ 2 < ⟪y₁, y₂⟫_ℝ := by
  rw [squareErrorLoss_def, squareErrorLoss_zero_left, norm_sub_sq_real, real_inner_comm y₂ y₁]
  constructor <;> intro h <;> linarith

/-- Every strict improvement under `squareErrorLoss` forces a strictly positive inner product
`0 < ⟪y₁, y₂⟫_ℝ`. -/
theorem inner_pos_of_squareErrorLoss_lt {m : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin m)}
    (h : squareErrorLoss y₁ y₂ < squareErrorLoss 0 y₂) : 0 < ⟪y₁, y₂⟫_ℝ :=
  lt_of_le_of_lt (mul_nonneg (by norm_num) (sq_nonneg ‖y₁‖)) (squareErrorLoss_lt_zero_iff.mp h)

/-- Whenever `1 ≤ ‖y₁‖`, strict improvement under `squareErrorLoss` implies the linear cone bound
`(1 / 2 : ℝ) * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ`. -/
theorem half_norm_lt_inner_of_one_le_norm {m : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin m)}
    (hnorm : 1 ≤ ‖y₁‖) (h : squareErrorLoss y₁ y₂ < squareErrorLoss 0 y₂) :
    (1 / 2 : ℝ) * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ := by
  have hle : ‖y₁‖ ≤ ‖y₁‖ ^ 2 := by nlinarith
  linarith [squareErrorLoss_lt_zero_iff.mp h]

/-- In dimension `m = 1`, for every unit-norm target `‖y₂‖ = 1`, strict improvement under
`squareErrorLoss` implies `(1 / 2 : ℝ) * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ`. -/
theorem squareErrorLoss_unit_target_fin1 {y₁ y₂ : EuclideanSpace ℝ (Fin 1)}
    (hy₂ : ‖y₂‖ = 1) (h : squareErrorLoss y₁ y₂ < squareErrorLoss 0 y₂) :
    (1 / 2 : ℝ) * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ := by
  have hpos : 0 < ⟪y₁, y₂⟫_ℝ := inner_pos_of_squareErrorLoss_lt h
  have hy₁_sq : ‖y₁‖ ^ 2 = (y₁ 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hy₂_sq : (y₂ 0) ^ 2 = 1 := by
    have h1 : ‖y₂‖ ^ 2 = 1 := by rw [hy₂, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at h1
  have hinner : ⟪y₁, y₂⟫_ℝ = y₁ 0 * y₂ 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_one, real_inner_eq_re_inner]; simp; ring
  have hinner_sq : ⟪y₁, y₂⟫_ℝ ^ 2 = ‖y₁‖ ^ 2 := by rw [hinner, hy₁_sq]; nlinarith [hy₂_sq]
  nlinarith [norm_nonneg y₁]

/-- For every positive dimension `m` (`[NeZero m]`), `squareErrorLoss` fails `IsWellSuitedLoss`. -/
theorem not_isWellSuitedLoss_squareErrorLoss {m : ℕ} [NeZero m] :
    ¬ IsWellSuitedLoss (squareErrorLoss (m := m)) := by
  rw [isWellSuitedLoss_iff]
  rintro ⟨c, hc, hWs⟩
  set e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hlt : squareErrorLoss (c • e₀) (c • e₀) < squareErrorLoss 0 (c • e₀) := by
    rw [squareErrorLoss_self, squareErrorLoss_zero_left, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    exact sq_pos_of_pos hc
  have hcone := hWs (c • e₀) (c • e₀) hlt
  rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hc,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm] at hcone
  simp only [conj_trivial] at hcone
  nlinarith

/-- For every dimension `m ≥ 2`, `squareErrorLoss` fails the linear cone bound even when restricted
to unit-norm targets `‖y₂‖ = 1`. -/
theorem not_unit_target_wslp_squareErrorLoss {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ c > 0, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m),
      ‖y₂‖ = 1 → squareErrorLoss y₁ y₂ < squareErrorLoss 0 y₂ → c * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ := by
  rintro ⟨c, hc, hWs⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₁ (1 : ℝ)
  let t : ℝ := min c 1 / 2
  have ht_pos : 0 < t := by positivity
  have ht_le_half : t ≤ 1 / 2 := by dsimp [t]; linarith [min_le_right c 1]
  have ht_lt_c : t < c := by dsimp [t]; linarith [min_le_left c 1]
  set y₁ : EuclideanSpace ℝ (Fin m) := (t ^ 2) • e₀ + t • e₁
  have hy₂_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hinner_01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, hne.symm]
  have hinner : ⟪y₁, e₀⟫_ℝ = t ^ 2 := by
    dsimp only [y₁]
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hy₂_norm,
      real_inner_comm e₀ e₁, hinner_01]
    simp
  have hy₁_sq : ‖y₁‖ ^ 2 = t ^ 4 + t ^ 2 := by
    dsimp only [y₁]
    rw [norm_add_sq_real, norm_smul, norm_smul, hy₂_norm,
      show ‖e₁‖ = 1 by simp [e₁], mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, inner_smul_left, inner_smul_right, hinner_01]
    ring
  have ht4 : t ^ 4 ≤ (1 / 4) * t ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have heq : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    nlinarith [sq_nonneg t]
  have hloss : squareErrorLoss y₁ e₀ < squareErrorLoss 0 e₀ := by
    rw [squareErrorLoss_lt_zero_iff, hy₁_sq, hinner]; linarith [sq_pos_of_pos ht_pos]
  have hcone := hWs y₁ e₀ hy₂_norm hloss
  rw [hinner] at hcone
  have hsq_lt : (c * ‖y₁‖) ^ 2 < (t ^ 2) ^ 2 := by nlinarith [mul_nonneg hc.le (norm_nonneg y₁)]
  have hsq_ge : (t ^ 2) ^ 2 < (c * ‖y₁‖) ^ 2 := by
    calc (t ^ 2) ^ 2 = t ^ 2 * t ^ 2 := by ring
      _ < c ^ 2 * t ^ 2 := mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos ht_pos)
      _ ≤ c ^ 2 * (t ^ 4 + t ^ 2) := by nlinarith [sq_nonneg (t ^ 2)]
      _ = (c * ‖y₁‖) ^ 2 := by rw [mul_pow, hy₁_sq]
  exact lt_irrefl _ (hsq_lt.trans hsq_ge)

/-- Smooth quadratic goal `f(y) = y 0 - 2 * (y 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)` witnessing
arbitrarily small non-ascent successful `squareErrorLoss` attacks. -/
def squareErrorDescentGoal (y : EuclideanSpace ℝ (Fin 2)) : ℝ := y 0 - 2 * (y 1) ^ 2

lemma squareErrorDescentGoal_def (y : EuclideanSpace ℝ (Fin 2)) :
    squareErrorDescentGoal y = y 0 - 2 * (y 1) ^ 2 := by rfl

@[simp, grind =] lemma squareErrorDescentGoal_apply (y : EuclideanSpace ℝ (Fin 2)) :
    squareErrorDescentGoal y = y 0 - 2 * (y 1) ^ 2 := by rfl

/-- Smooth box-type quadratic constraint `![(y 0) ^ 2 - 100, (y 1) ^ 2 - 100]` defining
`[-10, 10]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def squareErrorBoxConstraint (y : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![(y 0) ^ 2 - 100, (y 1) ^ 2 - 100]

lemma squareErrorBoxConstraint_def (y : EuclideanSpace ℝ (Fin 2)) :
    squareErrorBoxConstraint y = ![(y 0) ^ 2 - 100, (y 1) ^ 2 - 100] := by rfl

@[simp, grind =] lemma squareErrorBoxConstraint_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    squareErrorBoxConstraint y i = ![(y 0) ^ 2 - 100, (y 1) ^ 2 - 100] i := by rfl

private lemma hasGradientAt_squareErrorDescentGoal (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt squareErrorDescentGoal !₂[(1 : ℝ), -4 * y 1] y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(1 : ℝ), 0]) y := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(1 : ℝ), 0]) := by
      ext z; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    rw [heq]; exact (InnerProductSpace.toDual ℝ _ _).hasFDerivAt
  have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 1]) y := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 1]) := by
      ext z; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    rw [heq]; exact (InnerProductSpace.toDual ℝ _ _).hasFDerivAt
  refine (hc0.sub ((hc1.pow 2).const_mul 2)).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Regularity of the 2D problem `(id, squareErrorDescentGoal, squareErrorBoxConstraint)`. -/
theorem isRegularCompositeProblem_squareErrorDescent :
    IsRegularCompositeProblem
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      squareErrorDescentGoal squareErrorBoxConstraint := by
  rw [isRegularCompositeProblem_iff]
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ feasibleSet (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        squareErrorBoxConstraint ↔ (y 0) ^ 2 ≤ 100 ∧ (y 1) ^ 2 ≤ 100 := fun y ↦ by
    rw [mem_feasibleSet_iff]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h i ↦ ?_⟩
    · have h0 := h 0
      simp only [squareErrorBoxConstraint_apply, id_eq, Pi.zero_apply, Matrix.cons_val_zero] at h0
      linarith
    · have h1 := h 1
      simp only [squareErrorBoxConstraint_apply, id_eq, Pi.zero_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h1
      linarith
    · fin_cases i
      · simp only [squareErrorBoxConstraint_apply, id_eq, Pi.zero_apply]
        change (y 0) ^ 2 - 100 ≤ 0
        linarith [h.1]
      · simp only [squareErrorBoxConstraint_apply, id_eq, Pi.zero_apply]
        change (y 1) ^ 2 - 100 ≤ 0
        linarith [h.2]
  have hclosed : IsClosed (feasibleSet (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      squareErrorBoxConstraint) := by
    refine isClosed_feasibleSet continuous_id (continuous_pi fun i ↦ ?_)
    fin_cases i <;>
      exact (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).pow 2).sub continuous_const
  refine ⟨continuous_id, fun y ↦ (hasGradientAt_squareErrorDescentGoal y).differentiableAt,
    ⟨0, (hmem_iff 0).mpr ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
  · rw [isAmple_iff]
    set U : Set (EuclideanSpace ℝ (Fin 2)) := {y | (y 0) ^ 2 < 100 ∧ (y 1) ^ 2 < 100}
    have hU_open : IsOpen U :=
      (isOpen_lt (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).pow 2)
        continuous_const).inter
      (isOpen_lt (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).pow 2)
        continuous_const)
    have hU_sub : U ⊆ interior (feasibleSet id squareErrorBoxConstraint) :=
      interior_maximal (fun y hy ↦ (hmem_iff y).mpr ⟨hy.1.le, hy.2.le⟩) hU_open
    intro y hy
    rcases (hmem_iff y).mp hy with ⟨hy0, hy1⟩
    refine closure_mono hU_sub (mem_closure_iff_seq_limit.mpr
      ⟨fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • y, fun n ↦ ?_, ?_⟩)
    · have hn0 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
      have hn1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hsq : ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 < 1 := by nlinarith
      exact ⟨by simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]; nlinarith [sq_nonneg (y 0)],
        by simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]; nlinarith [sq_nonneg (y 1)]⟩
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
          ext n
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [hrew]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using hlim.smul_const y
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 15).of_isClosed_subset hclosed ?_
    intro y hy
    rcases (hmem_iff y).mp hy with ⟨hy0, hy1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ 15 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith
    nlinarith [norm_nonneg y]

/-- On `EuclideanSpace ℝ (Fin 2)`, the regular problem
`(id, squareErrorDescentGoal, squareErrorBoxConstraint)` satisfies that at `x = 0`, for every
`r > 0` there exist `r' ∈ Set.Ioc 0 r` and a successful `squareErrorLoss` directional attack `d` of
radius `r'` that strictly decreases the objective (`f (0 + d) < f 0`, hence is not an ascent
direction). -/
theorem exists_successful_squareErrorAttack_not_ascent_fin2 {r : ℝ} (hr : 0 < r) :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let f := squareErrorDescentGoal
    let c := squareErrorBoxConstraint
    IsRegularCompositeProblem Φ f c ∧
      ∃ r' ∈ Set.Ioc 0 r,
        ∃ d ∈ successfulAttackSet Φ c squareErrorLoss 0 r' (gradient f (Φ 0)),
          f (Φ (0 + d)) < f (Φ 0) ∧ ¬ IsAscentDirection Φ f c 0 d := by
  intro Φ f c
  refine ⟨isRegularCompositeProblem_squareErrorDescent, ?_⟩
  let r' : ℝ := min r 1
  have hr'_pos : 0 < r' := lt_min hr zero_lt_one
  have hr'_le_r : r' ≤ r := min_le_left r 1
  have hr'_le_one : r' ≤ 1 := min_le_right r 1
  let t : ℝ := r' / 2
  have ht_pos : 0 < t := half_pos hr'_pos
  have ht_le_half : t ≤ 1 / 2 := by dsimp [t]; linarith
  have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht4_le : t ^ 4 ≤ (1 / 4) * t ^ 2 := by
    have heq : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    nlinarith [sq_nonneg t]
  set d : EuclideanSpace ℝ (Fin 2) := !₂[t ^ 2, t]
  have hd_sq : ‖d‖ ^ 2 = t ^ 4 + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [d]; ring
  have hd_ball : d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r' := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht_eq : r' ^ 2 = 4 * t ^ 2 := by dsimp [t]; ring
    have hle : ‖d‖ ^ 2 ≤ r' ^ 2 := by linarith [hd_sq, ht4_le, ht_eq, sq_nonneg t]
    nlinarith [norm_nonneg d]
  have hd_feas : c (Φ 0 + diffNN Φ 0 d) ≤ 0 := by
    rw [add_diffNN_eq, zero_add]
    intro i
    have ht4_1 : (t ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    fin_cases i
    · simp only [Φ, id_eq, c, squareErrorBoxConstraint_apply, Pi.zero_apply, d]
      change (t ^ 2) ^ 2 - 100 ≤ 0
      linarith
    · simp only [Φ, id_eq, c, squareErrorBoxConstraint_apply, Pi.zero_apply, d]
      change t ^ 2 - 100 ≤ 0
      linarith
  have hgrad0 : gradient f (Φ 0) = !₂[(1 : ℝ), 0] := by
    simpa [Φ, f] using (hasGradientAt_squareErrorDescentGoal 0).gradient
  have he₀_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  have hnorm_dir : normalizedDir (gradient f (Φ 0)) = !₂[(1 : ℝ), 0] := by
    rw [hgrad0, normalizedDir_eq_inv_norm_smul, he₀_norm, inv_one, one_smul]
  have hsucc : d ∈ successfulAttackSet Φ c squareErrorLoss 0 r' (gradient f (Φ 0)) := by
    rw [mem_successfulAttackSet_iff, mem_feasibleAttackSet_iff]
    refine ⟨⟨hd_ball, hd_feas⟩, ?_⟩
    rw [diffNN_zero, hnorm_dir, show diffNN Φ 0 d = d by simp [Φ, diffNN_def],
      squareErrorLoss_lt_zero_iff, hd_sq]
    have hinner : ⟪d, !₂[(1 : ℝ), 0]⟫_ℝ = t ^ 2 := by
      simp [d, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinner]
    linarith [ht4_le, sq_pos_of_pos ht_pos]
  have hf_lt : f (Φ (0 + d)) < f (Φ 0) := by
    simp only [Φ, id_eq, f, squareErrorDescentGoal_apply, zero_add, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
    linarith [sq_pos_of_pos ht_pos]
  refine ⟨r', ⟨hr'_pos, hr'_le_r⟩, d, hsucc, hf_lt, fun hasc ↦ ?_⟩
  rw [isAscentDirection_iff] at hasc
  exact not_lt_of_gt hf_lt hasc.2

/-- Explicit counterexample witness `y₁ = (-1 / 10, -1)` and `y₂ = (1, 0)` on
`EuclideanSpace ℝ (Fin 2)` showing that `crossEntropyLoss` decreases strictly while the inner
product `⟪y₁, y₂⟫_ℝ = -1 / 10` is negative, hence `¬ IsWellSuitedLoss (crossEntropyLoss (m := 2))`.
-/
theorem crossEntropyLoss_counterexample_fin2 :
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 10, -1]
    let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    crossEntropyLoss y₁ y₂ < crossEntropyLoss 0 y₂ ∧ ⟪y₁, y₂⟫_ℝ = -1 / 10 := by
  intro y₁ y₂
  have hinner : ⟪y₁, y₂⟫_ℝ = -1 / 10 := by simp [y₁, y₂, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨?_, hinner⟩
  rw [crossEntropyLoss_eq_logSumExp_sub, crossEntropyLoss_eq_logSumExp_sub]
  have hlse0 : Finset.univ.logSumExp (0 : EuclideanSpace ℝ (Fin 2)).ofLp -
      ∑ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)).ofLp i * Finset.univ.softmax y₂.ofLp i =
        Real.log 2 := by simp [Finset.logSumExp_def]
  rw [hlse0]
  have hshift : y₁.ofLp = fun i : Fin 2 ↦ (![0, -9 / 10] : Fin 2 → ℝ) i + (-1 / 10) := by
    ext i; fin_cases i
    · simp [y₁]
    · simp [y₁]; norm_num
  have hlse1 : Finset.univ.logSumExp y₁.ofLp = Real.log (1 + Real.exp (-9 / 10)) - 1 / 10 := by
    rw [hshift, Finset.logSumExp_add_const Finset.univ_nonempty, Finset.logSumExp_def,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_zero]
    ring
  have hsm1 : Finset.univ.softmax y₂.ofLp 1 = 1 / (Real.exp 1 + 1) := by
    simp [Finset.softmax_apply, Fin.sum_univ_two, y₂]
  have hlin : ∑ i : Fin 2, y₁.ofLp i * Finset.univ.softmax y₂.ofLp i =
      -1 / 10 - (9 / 10) * Finset.univ.softmax y₂.ofLp 1 := by
    have hsum : Finset.univ.softmax y₂.ofLp 0 + Finset.univ.softmax y₂.ofLp 1 = 1 := by
      rw [← Fin.sum_univ_two]
      exact Finset.sum_softmax (Finset.univ_nonempty (α := Fin 2)) y₂.ofLp
    rw [Fin.sum_univ_two]
    simp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hsum]
  rw [hlse1, hlin, hsm1]
  have hexp1_gt : (5 / 2 : ℝ) < Real.exp 1 := by
    have hpow : (7 / 6 : ℝ) ^ 6 ≤ Real.exp (1 / 6) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]) 6
    rw [← Real.exp_nat_mul] at hpow
    have h6 : (6 : ℕ) * (1 / 6 : ℝ) = 1 := by norm_num
    rw [h6] at hpow
    linarith [show (5 / 2 : ℝ) < (7 / 6) ^ 6 by norm_num]
  have hterm2 : (9 / 10 : ℝ) * (1 / (Real.exp 1 + 1)) < 9 / 35 := by
    have : 1 / (Real.exp 1 + 1) < 2 / 7 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hexp_neg9_10 : Real.exp (-9 / 10) ≤ 400 / 841 := by
    have hsq : (841 / 400 : ℝ) ≤ Real.exp (9 / 10) := by
      have hp : (29 / 20 : ℝ) ^ 2 ≤ Real.exp (9 / 20) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (9 / 20 : ℝ)]) 2
      rw [← Real.exp_nat_mul] at hp
      have h2 : (2 : ℕ) * (9 / 20 : ℝ) = 9 / 10 := by norm_num
      rw [h2] at hp
      linarith [show (841 / 400 : ℝ) = (29 / 20) ^ 2 by norm_num]
    rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring, Real.exp_neg]
    have : (Real.exp (9 / 10))⁻¹ ≤ (841 / 400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
    linarith [show (841 / 400 : ℝ)⁻¹ = 400 / 841 by norm_num]
  have hexp_9_35 : Real.exp (9 / 35) ≤ 35 / 26 := by
    have hinv : (Real.exp (-9 / 35))⁻¹ ≤ (26 / 35 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (-9 / 35 : ℝ)])
    rw [show (-9 / 35 : ℝ) = -(9 / 35) by ring, Real.exp_neg, inv_inv] at hinv
    linarith [show (26 / 35 : ℝ)⁻¹ = 35 / 26 by norm_num]
  have hlog_sum : Real.log (1 + Real.exp (-9 / 10)) + 9 / 35 < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
    calc (1 + Real.exp (-9 / 10)) * Real.exp (9 / 35)
        ≤ (1 + 400 / 841) * (35 / 26) :=
          mul_le_mul (by linarith) hexp_9_35 (Real.exp_nonneg _) (by norm_num)
      _ < 2 := by norm_num
  linarith

/-- `crossEntropyLoss` fails `IsWellSuitedLoss` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isWellSuitedLoss_crossEntropyLoss_fin2 :
    ¬ IsWellSuitedLoss (crossEntropyLoss (m := 2)) := by
  rw [isWellSuitedLoss_iff]
  rintro ⟨c, hc, hWs⟩
  obtain ⟨hlt, hinner⟩ := crossEntropyLoss_counterexample_fin2
  have hcone := hWs (WithLp.toLp 2 ![-1 / 10, -1]) (WithLp.toLp 2 ![1, 0]) hlt
  rw [hinner] at hcone
  have hnonneg : 0 ≤ c * ‖(WithLp.toLp 2 ![-1 / 10, -1] : EuclideanSpace ℝ (Fin 2))‖ :=
    mul_nonneg hc.le (norm_nonneg _)
  linarith

/-- One-dimensional projected cross-entropy profile
`H(t) = logSumExp (t • y₂) - t * ∑ i, y₂_i * softmax(y₂)_i`. -/
noncomputable def projectedCEProfile {m : ℕ} (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  Finset.univ.logSumExp (t • y₂.ofLp) -
    t * ∑ i : Fin m, y₂.ofLp i * Finset.univ.softmax y₂.ofLp i

lemma projectedCEProfile_def {m : ℕ} (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projectedCEProfile y₂ t =
      Finset.univ.logSumExp (t • y₂.ofLp) -
        t * ∑ i : Fin m, y₂.ofLp i * Finset.univ.softmax y₂.ofLp i := by rfl

@[grind =] lemma projectedCEProfile_apply {m : ℕ} (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projectedCEProfile y₂ t =
      Finset.univ.logSumExp (t • y₂.ofLp) -
        t * ∑ i : Fin m, y₂.ofLp i * Finset.univ.softmax y₂.ofLp i := by rfl

/-- Reduction of rank-one projected `crossEntropyLoss` to `projectedCEProfile` at
`t = ‖y₂‖⁻¹ ^ 2 * ⟪y₂, y₁⟫_ℝ`. -/
theorem crossEntropyLoss_lineProj_eq_projectedCEProfile {m : ℕ} [NeZero m]
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    crossEntropyLoss (lineProj y₂ y₁) (lineProj y₂ y₂) =
      projectedCEProfile y₂ (‖y₂‖⁻¹ ^ 2 * ⟪y₂, y₁⟫_ℝ) := by
  rw [lineProj_self, lineProj_apply, crossEntropyLoss_eq_logSumExp_sub, projectedCEProfile_def]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]

/-- Evaluation of `crossEntropyLoss 0 (lineProj y₂ y₂)` as `projectedCEProfile y₂ 0`. -/
theorem crossEntropyLoss_zero_lineProj_eq_projectedCEProfile_zero {m : ℕ} [NeZero m]
    (y₂ : EuclideanSpace ℝ (Fin m)) :
    crossEntropyLoss 0 (lineProj y₂ y₂) = projectedCEProfile y₂ 0 := by
  rw [lineProj_self, crossEntropyLoss_eq_logSumExp_sub, projectedCEProfile_def]; simp

/-- Global convexity of `projectedCEProfile y₂` on `ℝ` when `m ≠ 0`. -/
theorem convexOn_projectedCEProfile {m : ℕ} [NeZero m] (y₂ : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (projectedCEProfile y₂) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hlse := (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := Fin m))).2
    (Set.mem_univ (s • y₂.ofLp)) (Set.mem_univ (t • y₂.ofLp)) ha hb hab
  have hlin : (a * s + b * t) • y₂.ofLp = a • (s • y₂.ofLp) + b • (t • y₂.ofLp) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [projectedCEProfile_def, smul_eq_mul] at hlse ⊢; rw [hlin]; linarith

/-- Global minimality of `projectedCEProfile y₂` at `t = 1`. -/
theorem projectedCEProfile_one_le {m : ℕ} [NeZero m]
    (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projectedCEProfile y₂ 1 ≤ projectedCEProfile y₂ t := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set p := Finset.univ.softmax y₂.ofLp
  set q := Finset.univ.softmax (t • y₂.ofLp)
  have hsum_p : ∑ i : Fin m, p i = 1 := Finset.sum_softmax hs y₂.ofLp
  have hsum_q : ∑ i : Fin m, q i = 1 := Finset.sum_softmax hs (t • y₂.ofLp)
  have hterm : ∀ i : Fin m,
      p i * ((t - 1) * y₂.ofLp i -
        (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp)) ≤ q i - p i := by
    intro i
    have hp : 0 < p i := Finset.softmax_pos hs y₂.ofLp i
    have hq : 0 < q i := Finset.softmax_pos hs (t • y₂.ofLp) i
    have hlog_p : Real.log (p i) = y₂.ofLp i - Finset.univ.logSumExp y₂.ofLp := by
      simp only [p, Finset.softmax_apply, Finset.logSumExp_def]
      rw [Real.log_div (Real.exp_pos _).ne' (Finset.sum_exp_pos hs y₂.ofLp).ne', Real.log_exp]
    have hlog_q : Real.log (q i) = t * y₂.ofLp i - Finset.univ.logSumExp (t • y₂.ofLp) := by
      simp only [q, Finset.softmax_apply, Finset.logSumExp_def, Pi.smul_apply, smul_eq_mul]
      rw [Real.log_div (Real.exp_pos _).ne' (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hs).ne',
        Real.log_exp]
    have hle : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne', hlog_q, hlog_p] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hp.le
    have hrhs : p i * (q i / p i - 1) = q i - p i := by field_simp [hp.ne']
    have hlhs : p i * (t * y₂.ofLp i - Finset.univ.logSumExp (t • y₂.ofLp) -
        (y₂.ofLp i - Finset.univ.logSumExp y₂.ofLp)) =
        p i * ((t - 1) * y₂.ofLp i -
          (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp)) := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_lhs : ∑ i : Fin m, p i * ((t - 1) * y₂.ofLp i -
      (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp)) =
      (t - 1) * (∑ i : Fin m, y₂.ofLp i * p i) -
        (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp) := by
    calc ∑ i : Fin m, p i * ((t - 1) * y₂.ofLp i -
            (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp))
        = ∑ i : Fin m, ((t - 1) * (y₂.ofLp i * p i) -
            (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp) * p i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (t - 1) * (∑ i : Fin m, y₂.ofLp i * p i) -
            (Finset.univ.logSumExp (t • y₂.ofLp) - Finset.univ.logSumExp y₂.ofLp) *
              (∑ i : Fin m, p i) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hsum_p, mul_one]
  have hsum_rhs : ∑ i : Fin m, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_q, hsum_p, sub_self]
  rw [hsum_lhs, hsum_rhs] at hsum
  simp only [projectedCEProfile_def, one_smul, one_mul]
  linarith

/-- First derivative formula for `projectedCEProfile y₂`:
`H'(t) = ⟪y₂, WithLp.toLp 2 (softmax (t • y₂) - softmax y₂)⟫_ℝ`. -/
theorem hasDerivAt_projectedCEProfile {m : ℕ} [NeZero m]
    (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (projectedCEProfile y₂)
      ⟪y₂,
        WithLp.toLp 2 (Finset.univ.softmax (t • y₂.ofLp) - Finset.univ.softmax y₂.ofLp)⟫_ℝ t := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin m, Real.exp (s * y₂.ofLp i))
      (∑ i : Fin m, Real.exp (t * y₂.ofLp i) * y₂.ofLp i) t := by
    simpa using HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
      ((hasDerivAt_id t).mul_const (y₂.ofLp i)).exp
  have hlse : HasDerivAt (fun s : ℝ ↦ Finset.univ.logSumExp (s • y₂.ofLp))
      ((∑ i : Fin m, Real.exp (t * y₂.ofLp i) * y₂.ofLp i) /
        ∑ j : Fin m, Real.exp (t * y₂.ofLp j)) t := by
    simpa [Finset.logSumExp_def] using hsum.log (Finset.sum_exp_pos hs (t • y₂.ofLp)).ne'
  refine (hlse.sub ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
  rw [Finset.sum_div, one_mul]
  simp only [PiLp.inner_apply, Pi.sub_apply, Finset.softmax_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp; ring

/-- Second derivative formula and softmax-variance identity for `projectedCEProfile y₂`:
`H''(t) = ∑ i, y₂_i² * p_i - (∑ i, y₂_i * p_i)² = ∑ i, (y₂_i - μ)² * p_i ≥ 0` where
`p = softmax (t • y₂)` and `μ = ∑ i, y₂_i * p_i`. -/
theorem hasDerivAt_projectedCEProfile_deriv {m : ℕ} [NeZero m]
    (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    let p := Finset.univ.softmax (t • y₂.ofLp)
    let μ := ∑ i : Fin m, y₂.ofLp i * p i
    HasDerivAt
        (fun s : ℝ ↦
          ⟪y₂, WithLp.toLp 2
            (Finset.univ.softmax (s • y₂.ofLp) - Finset.univ.softmax y₂.ofLp)⟫_ℝ)
        (∑ i : Fin m, (y₂.ofLp i) ^ 2 * p i - μ ^ 2) t ∧
      ∑ i : Fin m, (y₂.ofLp i) ^ 2 * p i - μ ^ 2 =
        ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i ∧
      0 ≤ ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i := by
  intro p μ
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set S : ℝ → ℝ := fun s ↦ ∑ j : Fin m, Real.exp (s * y₂.ofLp j)
  set N : ℝ → ℝ := fun s ↦ ∑ i : Fin m, y₂.ofLp i * Real.exp (s * y₂.ofLp i)
  have hS_ne : S t ≠ 0 := (Finset.sum_exp_pos hs (t • y₂.ofLp)).ne'
  have hS : HasDerivAt S (N t) t := by
    have hd : HasDerivAt S (∑ j : Fin m, Real.exp (t * y₂.ofLp j) * y₂.ofLp j) t := by
      simpa [S] using HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦
        ((hasDerivAt_id t).mul_const (y₂.ofLp j)).exp
    exact hd.congr_deriv (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have hN : HasDerivAt N (∑ i : Fin m, (y₂.ofLp i) ^ 2 * Real.exp (t * y₂.ofLp i)) t := by
    have hd : HasDerivAt N
        (∑ i : Fin m, y₂.ofLp i * (Real.exp (t * y₂.ofLp i) * y₂.ofLp i)) t := by
      simpa [N] using HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
        (((hasDerivAt_id t).mul_const (y₂.ofLp i)).exp).const_mul (y₂.ofLp i)
    exact hd.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hfun : (fun s : ℝ ↦
      ⟪y₂, WithLp.toLp 2
        (Finset.univ.softmax (s • y₂.ofLp) - Finset.univ.softmax y₂.ofLp)⟫_ℝ) =
      fun s ↦ N s / S s - ∑ i : Fin m, y₂.ofLp i * Finset.univ.softmax y₂.ofLp i := by
    ext s
    simp only [PiLp.inner_apply, Pi.sub_apply, Finset.softmax_apply, Pi.smul_apply, smul_eq_mul,
      S, N, Finset.sum_div]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
  have hderiv : HasDerivAt
      (fun s : ℝ ↦
        ⟪y₂, WithLp.toLp 2
          (Finset.univ.softmax (s • y₂.ofLp) - Finset.univ.softmax y₂.ofLp)⟫_ℝ)
      (∑ i : Fin m, (y₂.ofLp i) ^ 2 * p i - μ ^ 2) t := by
    rw [hfun]
    refine ((hN.div hS hS_ne).sub_const _).congr_deriv ?_
    have hdiv : ∀ a b s : ℝ, s ≠ 0 → (a * s - b * b) / s ^ 2 = a / s - (b / s) ^ 2 :=
      fun a b s hs0 ↦ by field_simp
    have hμ : μ = N t / S t := by
      simp only [μ, p, Finset.softmax_apply, Pi.smul_apply, smul_eq_mul, N, S, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq : (∑ i : Fin m, (y₂.ofLp i) ^ 2 * Real.exp (t * y₂.ofLp i)) / S t =
        ∑ i : Fin m, (y₂.ofLp i) ^ 2 * p i := by
      simp only [p, Finset.softmax_apply, Pi.smul_apply, smul_eq_mul, S, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiv _ _ _ hS_ne, hsq, hμ]
  have hvar_eq : ∑ i : Fin m, (y₂.ofLp i) ^ 2 * p i - μ ^ 2 =
      ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i := by
    have hexpand : ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i =
        ∑ i : Fin m, (y₂.ofLp i) ^ 2 * p i - 2 * μ * (∑ i : Fin m, y₂.ofLp i * p i) +
          μ ^ 2 * (∑ i : Fin m, p i) := by
      calc ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i
          = ∑ i : Fin m, ((y₂.ofLp i) ^ 2 * p i - 2 * μ * (y₂.ofLp i * p i) + μ ^ 2 * p i) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
    rw [hexpand, Finset.sum_softmax hs (t • y₂.ofLp)]; dsimp only [μ]; ring
  refine ⟨hderiv, hvar_eq, Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (Finset.univ.softmax_nonneg _ i)⟩

/-- Strict positivity dichotomy for the second derivative of `projectedCEProfile y₂`: the softmax
variance is strictly positive if and only if `y₂` is not a constant vector. -/
theorem projectedCEProfile_secondDeriv_pos_iff {m : ℕ} [NeZero m]
    (y₂ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    let p := Finset.univ.softmax (t • y₂.ofLp)
    let μ := ∑ i : Fin m, y₂.ofLp i * p i
    0 < ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i ↔ ¬ ∃ c : ℝ, y₂.ofLp = fun _ ↦ c := by
  intro p μ
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (y₂.ofLp i - μ) ^ 2 * p i :=
    fun i _ ↦ mul_nonneg (sq_nonneg _) (Finset.univ.softmax_nonneg _ i)
  have hzero_iff : ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i = 0 ↔
      ∃ c : ℝ, y₂.ofLp = fun _ ↦ c := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    constructor
    · intro hall
      refine ⟨μ, funext fun i ↦ ?_⟩
      have hi := hall i (Finset.mem_univ i)
      have hp_pos : p i ≠ 0 := (Finset.softmax_pos hs (t • y₂.ofLp) i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_right hp_pos))
    · rintro ⟨c, hc⟩ i _
      have hμ : μ = c := by
        dsimp only [μ, p]
        simp_rw [hc, ← Finset.mul_sum, Finset.sum_softmax hs (t • fun _ : Fin m ↦ c), mul_one]
      simp [hc, hμ]
  rw [← hzero_iff]
  have hge : 0 ≤ ∑ i : Fin m, (y₂.ofLp i - μ) ^ 2 * p i := Finset.sum_nonneg hnonneg
  exact ⟨fun hpos heq ↦ hpos.ne' heq, fun hne ↦ lt_of_le_of_ne hge (Ne.symm hne)⟩

/-- Whenever `y₂` is a constant multiple of the all-ones vector, `projectedCEProfile y₂` is
identically equal to `Real.log m`. -/
theorem projectedCEProfile_eq_log_of_const {m : ℕ} [NeZero m]
    {y₂ : EuclideanSpace ℝ (Fin m)} {c : ℝ} (hc : y₂.ofLp = fun _ ↦ c) (t : ℝ) :
    projectedCEProfile y₂ t = Real.log m := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  have hsmul : t • y₂.ofLp = fun _ ↦ t * c := by ext i; simp [hc]
  rw [projectedCEProfile_def, hsmul, Finset.logSumExp_const hs (t * c)]
  have hsum : ∑ i : Fin m, y₂.ofLp i * Finset.univ.softmax y₂.ofLp i = c := by
    simp_rw [hc, ← Finset.mul_sum, Finset.sum_softmax hs (fun _ : Fin m ↦ c), mul_one]
  rw [hsum, Finset.card_univ, Fintype.card_fin]; ring

/-- Strict convexity of `projectedCEProfile y₂` on `ℝ` whenever `y₂` is not a constant multiple of
the all-ones vector. -/
theorem strictConvexOn_projectedCEProfile {m : ℕ} [NeZero m]
    {y₂ : EuclideanSpace ℝ (Fin m)} (hnotconst : ¬ ∃ c : ℝ, y₂.ofLp = fun _ ↦ c) :
    StrictConvexOn ℝ Set.univ (projectedCEProfile y₂) := by
  refine strictConvexOn_of_deriv2_pos convex_univ
    (fun t _ ↦ (hasDerivAt_projectedCEProfile y₂ t).continuousAt.continuousWithinAt)
    fun t _ ↦ ?_
  have hderiv_fun : deriv (projectedCEProfile y₂) = fun s : ℝ ↦
      ⟪y₂, WithLp.toLp 2
        (Finset.univ.softmax (s • y₂.ofLp) - Finset.univ.softmax y₂.ofLp)⟫_ℝ :=
    funext fun s ↦ (hasDerivAt_projectedCEProfile y₂ s).deriv
  obtain ⟨hderiv2, hvar_eq, _⟩ := hasDerivAt_projectedCEProfile_deriv y₂ t
  change 0 < deriv (deriv (projectedCEProfile y₂)) t
  rw [hderiv_fun, hderiv2.deriv, hvar_eq]
  exact (projectedCEProfile_secondDeriv_pos_iff y₂ t).mpr hnotconst

/-- Strict global minimality of `projectedCEProfile y₂` at `t = 1` whenever `y₂` is not a constant
multiple of the all-ones vector. -/
theorem projectedCEProfile_one_lt {m : ℕ} [NeZero m]
    {y₂ : EuclideanSpace ℝ (Fin m)} (hnotconst : ¬ ∃ c : ℝ, y₂.ofLp = fun _ ↦ c)
    {t : ℝ} (ht : t ≠ 1) :
    projectedCEProfile y₂ 1 < projectedCEProfile y₂ t := by
  have hstrict := (strictConvexOn_projectedCEProfile hnotconst).2
    (Set.mem_univ (1 : ℝ)) (Set.mem_univ t) ht.symm
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmid := projectedCEProfile_one_le y₂ ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • t)
  simp only [smul_eq_mul] at hstrict hmid
  linarith

/-- Convexity implication on the 1D projected cross-entropy profile: because `H` is convex on `ℝ`
with global minimum at `t = 1`, `H(t) < H(0)` forces `0 < t`. -/
theorem pos_of_projectedCEProfile_lt_zero {m : ℕ} [NeZero m]
    {y₂ : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (h : projectedCEProfile y₂ t < projectedCEProfile y₂ 0) :
    0 < t := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hneg
  · exact lt_irrefl _ h
  · let a : ℝ := 1 / (1 - t)
    let b : ℝ := -t / (1 - t)
    have hden : 0 < 1 - t := by linarith
    have ha : 0 ≤ a := div_nonneg zero_le_one hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hcomb : a • t + b • (1 : ℝ) = 0 := by
      change a * t + b * 1 = 0; dsimp [a, b]; field_simp; ring
    have hconv := (convexOn_projectedCEProfile y₂).2 (Set.mem_univ t) (Set.mem_univ 1) ha hb hab
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
    have hmin := projectedCEProfile_one_le y₂ t
    have hle_t : a * projectedCEProfile y₂ t + b * projectedCEProfile y₂ 1 ≤
        (a + b) * projectedCEProfile y₂ t := by
      rw [add_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hmin hb) _
    rw [hab, one_mul] at hle_t
    exact lt_irrefl _ ((hconv.trans hle_t).trans_lt h)

/-- Rank-one projected cross-entropy alignment theorem: for every
`y₁, y₂ ∈ EuclideanSpace ℝ (Fin m)` with `m ≠ 0` and `y₂ ≠ 0`, strict improvement of
`crossEntropyLoss` after rank-one projection onto `ℝ ∙ y₂` guarantees `0 < ⟪y₁, y₂⟫_ℝ`. -/
theorem inner_pos_of_projected_crossEntropyLoss_lt {m : ℕ} [NeZero m]
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} (hy₂ : y₂ ≠ 0)
    (h : crossEntropyLoss (lineProj y₂ y₁) (lineProj y₂ y₂) <
      crossEntropyLoss 0 (lineProj y₂ y₂)) :
    0 < ⟪y₁, y₂⟫_ℝ := by
  rw [crossEntropyLoss_lineProj_eq_projectedCEProfile,
    crossEntropyLoss_zero_lineProj_eq_projectedCEProfile_zero] at h
  have ht_pos : 0 < ‖y₂‖⁻¹ ^ 2 * ⟪y₂, y₁⟫_ℝ := pos_of_projectedCEProfile_lt_zero h
  have hinv_pos : 0 < ‖y₂‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy₂))
  rw [real_inner_comm]
  exact pos_of_mul_pos_right ht_pos hinv_pos.le

end LossAnalysis

end Papers.arxiv_2510_01461
