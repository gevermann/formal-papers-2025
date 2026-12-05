module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.Mollification

/-!
# Counterexamples for Compiled-Source Discrepancies

This module constructs concrete, compiling counterexamples on `UnitAddTorus (Fin 1)` (and
re-exports the smoothing-kernel counterexample from `Mollification`) documenting the mathematical
discrepancies between the literal formulas in
`th49_aiming_weak_KAM_en_ba.tex` (`arXiv:2506.21373v2`) and their
corrected counterparts formalized in `LowerBound` and `Mollification`, under standard Lean axioms:

- **Upper Moreau–Yosida supergradient scaling `(K4)`**: `upperMoreauSupergrad_inv_sq_counterexample`
  constructs `φ(y) = -torusDist y 0` (`1`-Lipschitz on `UnitAddTorus (Fin 1)`),
  `x = toUnitAddTorus (single 0 (1 / 4))`, `κ = 1 / 10`, and an upper Moreau–Yosida maximizer
  `b = single 0 (-1 / 10)` for which the literal `\varkappa^{-2} b^⊤` formula
  `(1 / κ ^ 2) • rowVec b` fails both `(K4)` (`∉ proximalSuperdiff φ (torusShift x b)`) and
  `(K5)` (`1 < ‖(1 / κ ^ 2) • rowVec b‖`), whereas the corrected `\varkappa^{-1} b^⊤` formula
  `upperMoreauSupergrad b κ` satisfies both.
- **Nonnegativity of smoothing kernels**: `signed_smoothing_kernel_counterexample` records the
  smooth compactly supported unit-integral signed kernel constructed in `Mollification` whose
  convolution fails to preserve the viscosity subsolution inequality.

## Main declarations

- `Papers.arxiv_2506_21373.upperMoreauSupergrad_inv_sq_counterexample`
- `Papers.arxiv_2506_21373.signed_smoothing_kernel_counterexample`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{lower:prop:superdiff}` `(K4)` (line 261):
  `upperMoreauSupergrad_inv_sq_counterexample`
- `\label{mather:lm:subsol}` (line 486): `signed_smoothing_kernel_counterexample`

## Formalization notes

- In `(K4)` (`\label{lower:prop:superdiff}`, line 261 of `th49_aiming_weak_KAM_en_ba.tex`,
  `arXiv:2506.21373v2`), the proximal supergradient formula prints
  `p^\varkappa[x] \triangleq \varkappa^{-2}(b^\varkappa[x])^\top` in
  `\partial_P^+\phi(x + b^\varkappa[x])` from v1 despite the `1/(2\varkappa)` penalty in the upper
  Moreau–Yosida transform `\phi^\varkappa` (lines 253–255), which requires `\varkappa^{-1}`. Theorem
  `upperMoreauSupergrad_inv_sq_counterexample` shows that for `φ(y) = -torusDist y 0`,
  `x = toUnitAddTorus (single 0 (1 / 4))`, `κ = 1 / 10`, and `b = single 0 (-1 / 10)`,
  `(1 / κ ^ 2) • rowVec b` violates both `(K4)` and `(K5)`, whereas `upperMoreauSupergrad b κ`
  satisfies both.
- In `\label{mather:lm:subsol}` (lines 485–489 of `th49_aiming_weak_KAM_en_ba.tex`,
  `arXiv:2506.21373v2`, line 486), nonnegativity `\eta \ge 0` is omitted from the definition of a
  smoothing kernel; `signed_smoothing_kernel_counterexample` exhibits a smooth compactly supported
  unit-integral signed kernel breaking subsolution stability.
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap MeasureTheory Metric
open scoped RealInnerProductSpace

private local instance instFactZeroLtOneCounterexamples : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Helpers for 1-dimensional torus distance near zero -/

section Fin1Helpers

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)]
  rfl

private lemma torusDist_torusShift_zero_fin1 {v : EuclideanSpace ℝ (Fin 1)} (hv : ‖v‖ ≤ 1 / 2) :
    torusDist (torusShift (0 : UnitAddTorus (Fin 1)) v) 0 = ‖v‖ := by
  rw [torusDist_eq_sqrt_sum_dist_sq, Finset.univ_unique, Finset.sum_singleton,
    Real.sqrt_sq dist_nonneg, torusShift_apply, Pi.zero_apply, zero_add, dist_zero_right]
  have hv0 : |v 0| ≤ (1 : ℝ) / 2 := by simpa [norm_fin1_eq_abs] using hv
  have hnorm : ‖((v (default : Fin 1) : ℝ) : UnitAddCircle)‖ = |v 0| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hv0)
  rw [hnorm, norm_fin1_eq_abs]

private lemma torusDist_toUnitAddTorus_zero_fin1 {v : EuclideanSpace ℝ (Fin 1)}
    (hv : ‖v‖ ≤ 1 / 2) :
    torusDist (Dynamics.toUnitAddTorus v) 0 = ‖v‖ := by
  simpa [torusShift_def] using torusDist_torusShift_zero_fin1 hv

end Fin1Helpers

/-! ### Counterexample 1: `(K4)` `\varkappa^{-2}` scaling vs. `\varkappa^{-1}` -/

section UpperMoreauSupergradCounterexample

/-- Concrete Case-1 counterexample to the literal `\varkappa^{-2}` scaling in `(K4)`
(`\label{lower:prop:superdiff}`, line 261 of `th49_aiming_weak_KAM_en_ba.tex`): on
`UnitAddTorus (Fin 1)`, for `φ(y) = -torusDist y 0` (`1`-Lipschitz),
`x = toUnitAddTorus (single 0 (1 / 4))`, `κ = 1 / 10`, and upper Moreau–Yosida maximizer
`b = single 0 (-1 / 10)`, `(1 / κ ^ 2) • rowVec b` neither lies in
`proximalSuperdiff φ (torusShift x b)` nor satisfies the `(K5)` norm bound `≤ 1`, whereas
`upperMoreauSupergrad b κ` satisfies both. -/
theorem upperMoreauSupergrad_inv_sq_counterexample :
    let φ : UnitAddTorus (Fin 1) → ℝ := fun y ↦ -torusDist y 0
    let x : UnitAddTorus (Fin 1) := Dynamics.toUnitAddTorus (EuclideanSpace.single 0 (1 / 4 : ℝ))
    let κ : ℝ := 1 / 10
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-1 / 10 : ℝ)
    IsTorusLipschitz 1 φ ∧
      IsUpperMoreauMaximizer φ κ x b ∧
      (1 / κ ^ 2) • rowVec b ∉ proximalSuperdiff φ (torusShift x b) ∧
      1 < ‖(1 / κ ^ 2) • rowVec b‖ ∧
      upperMoreauSupergrad b κ ∈ proximalSuperdiff φ (torusShift x b) ∧
      ‖upperMoreauSupergrad b κ‖ ≤ 1 := by
  intro φ x κ b
  have hφ : IsTorusLipschitz 1 φ := by
    refine ⟨zero_le_one, fun y₁ y₂ ↦ ?_⟩
    rw [one_mul]
    dsimp only [φ]
    rw [neg_sub_neg]
    exact abs_sub_le_iff.mpr ⟨by linarith [torusDist_triangle y₂ y₁ 0, torusDist_comm y₁ y₂],
      by linarith [torusDist_triangle y₁ y₂ 0]⟩
  let x' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 4 : ℝ)
  have hx_eq : x = Dynamics.toUnitAddTorus x' := rfl
  have hφ_small : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ < 1 / 4 →
      φ (torusShift x v) = -(1 / 4 + v 0) := by
    intro v hv
    have hv0 : |v 0| < 1 / 4 := by rwa [← norm_fin1_eq_abs]
    have hv_bounds := abs_lt.mp hv0
    have hz_pos : 0 < 1 / 4 + v 0 := by linarith
    have hz_lt : 1 / 4 + v 0 < 1 / 2 := by linarith
    have hz0 : (x' + v) 0 = 1 / 4 + v 0 := by simp [x']
    have hz_norm : ‖x' + v‖ = 1 / 4 + v 0 := by
      rw [norm_fin1_eq_abs, hz0, abs_of_pos hz_pos]
    have hshift : torusShift x v = Dynamics.toUnitAddTorus (x' + v) := by
      rw [hx_eq, toUnitAddTorus_add_eq_torusShift]
    dsimp only [φ]
    rw [hshift, torusDist_toUnitAddTorus_zero_fin1 (by rw [hz_norm]; linarith), hz_norm]
  have hb_norm : ‖b‖ = 1 / 10 := by
    rw [norm_fin1_eq_abs]
    simp [b]
    norm_num
  have hb_0 : b 0 = -1 / 10 := by simp [b]
  have hφ_b : φ (torusShift x b) = -3 / 20 := by
    rw [hφ_small b (by rw [hb_norm]; norm_num), hb_0]
    norm_num
  have hmax : IsUpperMoreauMaximizer φ κ x b := by
    rw [isUpperMoreauMaximizer_iff]
    intro v
    have hb_val : φ (torusShift x b) - ‖b‖ ^ 2 / (2 * κ) = -1 / 5 := by
      rw [hφ_b, hb_norm]
      dsimp only [κ]
      norm_num
    rw [hb_val]
    by_cases hv : ‖v‖ < 1 / 4
    · have hφv := hφ_small v hv
      have hv_sq : ‖v‖ ^ 2 = (v 0) ^ 2 := by
        rw [norm_fin1_eq_abs, sq_abs]
      rw [hφv, hv_sq]
      dsimp only [κ]
      rw [show v 0 ^ 2 / (2 * (1 / 10 : ℝ)) = 5 * (v 0) ^ 2 by ring]
      nlinarith [sq_nonneg (v 0 + 1 / 10)]
    · have hv_ge : 1 / 4 ≤ ‖v‖ := not_lt.mp hv
      have hv_sq : (1 / 4 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hv_ge 2
      have hφv_le : φ (torusShift x v) ≤ 0 := by
        dsimp only [φ]
        linarith [torusDist_nonneg (torusShift x v) 0]
      dsimp only [κ]
      rw [show ‖v‖ ^ 2 / (2 * (1 / 10 : ℝ)) = 5 * ‖v‖ ^ 2 by ring]
      linarith
  have hnot_mem : (1 / κ ^ 2) • rowVec b ∉ proximalSuperdiff φ (torusShift x b) := by
    intro hp
    rw [mem_proximalSuperdiff_iff] at hp
    obtain ⟨α, hα, σ, hσ, hprox⟩ := hp
    let t : ℝ := min (min α (1 / 4)) (1 / (σ + 1))
    have ht_pos : 0 < t := lt_min (lt_min hα (by norm_num)) (by positivity)
    have ht_le_α : t ≤ α := (min_le_left _ _).trans (min_le_left _ _)
    have ht_le_quarter : t ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have ht_le_inv : t ≤ 1 / (σ + 1) := min_le_right _ _
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) t
    have hw_norm : ‖w‖ = t := by
      rw [norm_fin1_eq_abs]
      simp [w, abs_of_pos ht_pos]
    have hw_ball : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) α := by
      rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
      exact ht_le_α
    have hshift_bw : torusShift (torusShift x b) w = Dynamics.toUnitAddTorus (x' + (b + w)) := by
      rw [torusShift_add, hx_eq, toUnitAddTorus_add_eq_torusShift]
    have hz0 : (x' + (b + w)) 0 = 3 / 20 + t := by
      simp [x', b, w]
      ring
    have hz_pos : 0 < 3 / 20 + t := by linarith
    have hz_le_half : 3 / 20 + t ≤ 1 / 2 := by linarith
    have hz_norm : ‖x' + (b + w)‖ = 3 / 20 + t := by
      rw [norm_fin1_eq_abs, hz0, abs_of_pos hz_pos]
    have hφ_bw : φ (torusShift (torusShift x b) w) = -(3 / 20 + t) := by
      dsimp only [φ]
      rw [hshift_bw, torusDist_toUnitAddTorus_zero_fin1 (by rw [hz_norm]; exact hz_le_half),
        hz_norm]
    have hp_w : ((1 / κ ^ 2) • rowVec b) w = -10 * t := by
      simp [b, w, EuclideanSpace.inner_single_left, κ]
      ring
    have hineq := hprox w hw_ball
    rw [hφ_bw, hφ_b, hp_w, hw_norm] at hineq
    have hσt : σ * t ≤ 1 := by
      calc
        σ * t ≤ σ * (1 / (σ + 1)) := mul_le_mul_of_nonneg_left ht_le_inv hσ
        _ = σ / (σ + 1) := mul_one_div σ (σ + 1)
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have hnorm_bad : 1 < ‖(1 / κ ^ 2) • rowVec b‖ := by
    rw [norm_smul, norm_rowVec, hb_norm]
    dsimp only [κ]
    norm_num
  exact ⟨hφ, hmax, hnot_mem, hnorm_bad,
    upperMoreauSupergrad_mem_proximalSuperdiff (by norm_num [κ]) hmax,
    norm_upperMoreauSupergrad_le hφ (by norm_num [κ]) hmax⟩

end UpperMoreauSupergradCounterexample

/-! ### Counterexample 2: Signed smoothing kernel in subsolution mollification -/

section SmoothingKernelCounterexample

/-- Summary re-export of `exists_signed_kernel_not_isSubsolution` (`Mollification.lean`): without
nonnegativity `η ≥ 0`, a smooth compactly supported unit-integral kernel `η ∈ C^∞(ℝ¹)` need not
preserve the viscosity subsolution inequality under convolution. -/
theorem signed_smoothing_kernel_counterexample :
    ∃ (L : UnitAddTorus (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (φ : UnitAddTorus (Fin 1) → ℝ)
      (η : EuclideanSpace ℝ (Fin 1) → ℝ)
      (H_bar K δ : ℝ),
      Continuous L ∧ IsSuperlinearLagrangian L ∧
      IsSubsolution L φ H_bar ∧ IsTorusLipschitz K φ ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → η v = 0) ∧
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, η v) = 1 ∧
      (∫ v, η v) = 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      ¬ IsSubsolution L (mollifyTorus φ η δ)
          (H_bar + lagrangianModulus L (feedbackBound L K) δ) :=
  exists_signed_kernel_not_isSubsolution

end SmoothingKernelCounterexample

end Papers.arxiv_2506_21373
