module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Expansiveness for
   flows on noncompact spaces", arXiv:2510.13224, https://arxiv.org/abs/2510.13224. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2510_13224.Defs
public import Papers.arxiv_2510_13224.Examples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2510_13224.MainTheorems

/-!
# Concrete Dynamical Systems and Non-Degenerate Witnesses

Concrete ODE verification, separating examples, and non-degenerate intended-domain witnesses
for *Expansiveness for flows on noncompact spaces* (`arXiv:2510.13224`):
1. ODE verification for Example 1.6: `linExpPlaneFlow` solves
   `x'(t) = 1`, `y'(t) = y(t)` on `ℝ²` (`hasDerivAt_linExpPlaneFlow`).
2. Compact rescaling-expansive flow with non-isolated singularities: the logistic flow on `[0, 1]`
   (`logisticFlow`) is rescaling expansive (`isRescalingExpansiveFlow_logisticFlow`), has
   non-isolated singularity `0` (`not_isolated_zero_logisticFlow`), and is neither topological
   expansive (`not_isTopologicalExpansiveFlow_logisticFlow`) nor Bowen-Walters expansive
   (`not_isExpansiveFlow_logisticFlow`), illustrating Theorem 2.
3. Dynamical isolation at infinity: `translationFlow (1, 0)` on `ℝ²` fails dynamical isolation at
   infinity (`not_isDynamicallyIsolatedAtInfinity_translationFlow_prod`), whereas
   `translationFlow (1 : ℝ)` on `ℝ` and `radialPlaneFlow` on `PuncturedPlane3` are dynamically
   isolated at infinity (`isDynamicallyIsolatedAtInfinity_translationFlow_real_one`,
   `isDynamicallyIsolatedAtInfinity_radialPlaneFlow`), providing noncompact witnesses for
   Theorem 4.
4. Compact connected witness with a periodic orbit: unit-speed rotation `circleRotationFlow` on
   `AddCircle (1 : ℝ)` is expansive and topological expansive, has every point periodic of minimal
   period `1`, has periodic orbit count `v(t) = 1` for `t ≥ 1`, and has periodic orbit growth rate
   `0` (`periodicOrbitGrowthRate_circleRotationFlow`).

## Main declarations

- `Papers.arxiv_2510_13224.hasDerivAt_linExpPlaneFlow`: ODE verification for Example 1.6.
- `Papers.arxiv_2510_13224.logisticFlow`: logistic flow on `Set.Icc (0 : ℝ) 1`.
- `Papers.arxiv_2510_13224.isRescalingExpansiveFlow_logisticFlow`: rescaling expansivity of
  `logisticFlow`.
- `Papers.arxiv_2510_13224.not_isTopologicalExpansiveFlow_logisticFlow`: failure of topological
  expansivity for `logisticFlow`.
- `Papers.arxiv_2510_13224.not_isDynamicallyIsolatedAtInfinity_translationFlow_prod`: failure of
  dynamical isolation at infinity for `translationFlow ((1 : ℝ), (0 : ℝ))`.
- `Papers.arxiv_2510_13224.isDynamicallyIsolatedAtInfinity_translationFlow_real_one`,
  `Papers.arxiv_2510_13224.isDynamicallyIsolatedAtInfinity_radialPlaneFlow`: dynamical isolation
  at infinity on noncompact spaces.
- `Papers.arxiv_2510_13224.circleRotationFlow`: unit-speed circle rotation flow on
  `AddCircle (1 : ℝ)` with periodic orbit count and growth rate computations.

## Source correspondence

Corresponds to Example 1.6, the discussion following Definition 1.1 and
Theorem 2 in Sections 1 and 2, and the dynamical isolation at infinity remarks
preceding Theorem 4 in Section 1 of
`expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13224

open Set Filter Topology ENNReal EReal

/-! ### ODE verification for Example 1.6 -/

section Example16ODE

/-- Example 1.6: the flow `ϕ_t(x, y) = (x + t, e^t y)` differentiates in `t`
to the vector field `V(x, y) = (1, y)`. -/
theorem hasDerivAt_linExpPlaneFlow (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ linExpPlaneFlow s p) (1, (linExpPlaneFlow t p).2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p.1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add p.1
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp s * p.2) (Real.exp t * p.2) t :=
    (Real.hasDerivAt_exp t).mul_const p.2
  exact h1.prodMk h2

end Example16ODE

/-! ### Compact rescaling-expansive flow with non-isolated singularities (`[0, 1]`) -/

section LogisticFlow

private lemma logistic_denom_pos (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - x + x * Real.exp t := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h2 : 0 < x * Real.exp t := mul_pos hx0 (Real.exp_pos t)
    linarith

/-- The logistic flow `ϕ_t(x) = (x e^t) / (1 - x + x e^t)` on the compact interval `[0, 1]`. -/
@[expose] noncomputable def logisticFlow : Flow ℝ (Set.Icc (0 : ℝ) 1) where
  toFun t x :=
    ⟨(x.1 * Real.exp t) / (1 - x.1 + x.1 * Real.exp t), by
      have hden := logistic_denom_pos t x.2
      refine ⟨div_nonneg (mul_nonneg x.2.1 (Real.exp_nonneg t)) hden.le, ?_⟩
      rw [div_le_one hden]
      linarith [x.2.2]⟩
  cont' := by
    have hx : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) 1 ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hexp : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) 1 ↦ Real.exp p.1) :=
      Real.continuous_exp.comp continuous_fst
    refine Continuous.subtype_mk ((hx.mul hexp).div
      ((continuous_const.sub hx).add (hx.mul hexp)) fun p ↦ ?_) _
    exact (logistic_denom_pos p.1 p.2.2).ne'
  map_add' t s x := by
    ext1
    dsimp
    have hd1 : 1 - x.1 + x.1 * Real.exp s ≠ 0 := (logistic_denom_pos s x.2).ne'
    have hnum : (x.1 * Real.exp s / (1 - x.1 + x.1 * Real.exp s)) * Real.exp t =
        (x.1 * Real.exp (t + s)) / (1 - x.1 + x.1 * Real.exp s) := by
      rw [Real.exp_add]
      field_simp [hd1]
    have hden : 1 - x.1 * Real.exp s / (1 - x.1 + x.1 * Real.exp s) +
        x.1 * Real.exp s / (1 - x.1 + x.1 * Real.exp s) * Real.exp t =
        (1 - x.1 + x.1 * Real.exp (t + s)) / (1 - x.1 + x.1 * Real.exp s) := by
      rw [Real.exp_add]
      field_simp [hd1]
      ring
    rw [hden, hnum, div_div_div_cancel_right₀ hd1]
  map_zero' x := by
    ext1
    simp

/-- Definitional unfolding of the coordinate map of `logisticFlow`. -/
lemma logisticFlow_val_def :
    (fun (t : ℝ) (x : Set.Icc (0 : ℝ) 1) ↦ (logisticFlow t x).1) =
      fun t x ↦ (x.1 * Real.exp t) / (1 - x.1 + x.1 * Real.exp t) := rfl

/-- Evaluation of `logisticFlow` in ambient real coordinates. -/
@[simp]
lemma logisticFlow_apply_val (t : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    (logisticFlow t x).1 = (x.1 * Real.exp t) / (1 - x.1 + x.1 * Real.exp t) := rfl

/-- The singularities of `logisticFlow` are precisely the endpoints `0` and `1`. -/
theorem mem_singSet_logisticFlow_iff (x : Set.Icc (0 : ℝ) 1) :
    x ∈ singSet logisticFlow ↔ x.1 = 0 ∨ x.1 = 1 := by
  refine ⟨fun hsing ↦ ?_, fun h01 t ↦ ?_⟩
  · have h1 : (logisticFlow 1 x).1 = x.1 := congrArg Subtype.val (hsing 1)
    rw [logisticFlow_apply_val] at h1
    have hden : 1 - x.1 + x.1 * Real.exp 1 ≠ 0 := (logistic_denom_pos 1 x.2).ne'
    have hmul : x.1 * Real.exp 1 = x.1 * (1 - x.1 + x.1 * Real.exp 1) :=
      (div_eq_iff hden).mp h1
    have hfac : x.1 * (1 - x.1) * (Real.exp 1 - 1) = 0 := by linarith
    have hexp_ne : Real.exp 1 - 1 ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    rcases mul_eq_zero.mp hfac with h0 | hne
    · rcases mul_eq_zero.mp h0 with hx0 | hx1
      · exact Or.inl hx0
      · exact Or.inr (by linarith)
    · exact False.elim (hexp_ne hne)
  · ext1
    rw [logisticFlow_apply_val]
    rcases h01 with h | h <;> simp [h]

/-- The singularity `0 ∈ [0, 1]` of `logisticFlow` is not an isolated point. -/
theorem not_isolated_zero_logisticFlow :
    ¬ ∃ r : ℝ, 0 < r ∧ Metric.ball (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) r =
      {⟨0, by norm_num⟩} := by
  rintro ⟨r, hr_pos, hball⟩
  let y₀ : ℝ := min (1 / 2) (r / 2)
  have hy₀_pos : 0 < y₀ := lt_min (by norm_num) (half_pos hr_pos)
  have hy₀_le1 : y₀ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hy₀_lt_r : y₀ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  let y : Set.Icc (0 : ℝ) 1 := ⟨y₀, ⟨hy₀_pos.le, hy₀_le1⟩⟩
  have hy_mem : y ∈ Metric.ball (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    dsimp [y]
    rw [sub_zero, abs_of_pos hy₀_pos]
    exact hy₀_lt_r
  rw [hball, Set.mem_singleton_iff] at hy_mem
  have hy_eq : y₀ = 0 := congrArg Subtype.val hy_mem
  linarith

/-- The logistic flow on `[0, 1]` is rescaling expansive. -/
theorem isRescalingExpansiveFlow_logisticFlow : IsRescalingExpansiveFlow logisticFlow := by
  intro ε hε
  let c : ℝ := min (1 / 2) ((Real.exp ε - 1) / (Real.exp ε + 1))
  have hexp1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_exp : c ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := min_le_right _ _
  have h1mc_pos : 0 < 1 - c := by linarith
  have h1pc_pos : 0 < 1 + c := by linarith
  have hc_mobius : (1 + c) / (1 - c) ≤ Real.exp ε := by
    rw [div_le_iff₀ h1mc_pos]
    have h1 : c * (Real.exp ε + 1) ≤ Real.exp ε - 1 :=
      (le_div_iff₀ (by linarith : 0 < Real.exp ε + 1)).mp hc_exp
    linarith
  have hc_mobius_inv : Real.exp (-ε) ≤ (1 - c) / (1 + c) := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (div_pos h1pc_pos h1mc_pos) hc_mobius
  let δfun : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ c * x.1 * (1 - x.1)
  have hδ_cont : Continuous δfun :=
    (continuous_const.mul continuous_subtype_val).mul
      (continuous_const.sub continuous_subtype_val)
  have hδ_nonneg : ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ δfun x := fun x ↦ by
    dsimp [δfun]
    exact mul_nonneg (mul_nonneg hc_pos.le x.2.1) (sub_nonneg.mpr x.2.2)
  have hδ_zero : ∀ x : Set.Icc (0 : ℝ) 1, δfun x = 0 ↔ x ∈ singSet logisticFlow := fun x ↦ by
    rw [mem_singSet_logisticFlow_iff]
    dsimp [δfun]
    refine ⟨fun h0 ↦ ?_, fun h01 ↦ ?_⟩
    · rcases mul_eq_zero.mp h0 with hcx | hx1
      · rcases mul_eq_zero.mp hcx with hc0 | hx0
        · exact False.elim (hc_pos.ne' hc0)
        · exact Or.inl hx0
      · exact Or.inr (by linarith)
    · rcases h01 with h | h <;> simp [h]
  refine ⟨⟨⟨δfun, hδ_cont⟩, hδ_nonneg, hδ_zero⟩, fun x y α _ hα0 hdist ↦ ?_⟩
  have hd0 := hdist 0
  rw [logisticFlow.map_zero_apply, hα0, logisticFlow.map_zero_apply,
    Subtype.dist_eq, Real.dist_eq] at hd0
  change |x.1 - y.1| ≤ δfun x at hd0
  by_cases hsing : x ∈ singSet logisticFlow
  · rw [(hδ_zero x).mpr hsing] at hd0
    have hxy : x = y := Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hd0))
    exact ⟨0, ⟨neg_nonpos.mpr hε.le, hε.le⟩, by rw [logisticFlow.map_zero_apply, hxy]⟩
  · have hx01 := mt (mem_singSet_logisticFlow_iff x).mpr hsing
    push Not at hx01
    have hx0 : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx01.1)
    have hx1 : 0 < 1 - x.1 := sub_pos.mpr (lt_of_le_of_ne x.2.2 hx01.2)
    have habs : |x.1 - y.1| ≤ c * x.1 * (1 - x.1) := hd0
    have hcx : c * x.1 * (1 - x.1) ≤ c * x.1 :=
      mul_le_of_le_one_right (mul_nonneg hc_pos.le hx0.le) (by linarith)
    have hcx1 : c * x.1 * (1 - x.1) ≤ c * (1 - x.1) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc_pos.le x.2.2) hx1.le
    have hy_lo : x.1 * (1 - c) ≤ y.1 := by
      have h2 : x.1 - y.1 ≤ c * x.1 * (1 - x.1) := (abs_le.mp habs).2
      calc x.1 * (1 - c) = x.1 - c * x.1 := by ring
        _ ≤ y.1 := by linarith
    have hy_hi : y.1 ≤ x.1 * (1 + c) := by
      have h1 : -(c * x.1 * (1 - x.1)) ≤ x.1 - y.1 := (abs_le.mp habs).1
      calc y.1 ≤ x.1 + c * x.1 := by linarith
        _ = x.1 * (1 + c) := by ring
    have h1my_lo : (1 - x.1) * (1 - c) ≤ 1 - y.1 := by
      have h1 : -(c * x.1 * (1 - x.1)) ≤ x.1 - y.1 := (abs_le.mp habs).1
      calc (1 - x.1) * (1 - c) = (1 - x.1) - c * (1 - x.1) := by ring
        _ ≤ 1 - y.1 := by linarith
    have h1my_hi : 1 - y.1 ≤ (1 - x.1) * (1 + c) := by
      have h2 : x.1 - y.1 ≤ c * x.1 * (1 - x.1) := (abs_le.mp habs).2
      calc 1 - y.1 ≤ (1 - x.1) + c * (1 - x.1) := by linarith
        _ = (1 - x.1) * (1 + c) := by ring
    have hy0 : 0 < y.1 := lt_of_lt_of_le (mul_pos hx0 h1mc_pos) hy_lo
    have hy1 : 0 < 1 - y.1 := lt_of_lt_of_le (mul_pos hx1 h1mc_pos) h1my_lo
    let R : ℝ := (y.1 * (1 - x.1)) / (x.1 * (1 - y.1))
    have hR_pos : 0 < R := div_pos (mul_pos hy0 hx1) (mul_pos hx0 hy1)
    have hR_le : R ≤ Real.exp ε := by
      have hnum : y.1 * (1 - x.1) ≤ (x.1 * (1 + c)) * (1 - x.1) :=
        mul_le_mul_of_nonneg_right hy_hi hx1.le
      have hden : (x.1 * (1 - x.1)) * (1 - c) ≤ x.1 * (1 - y.1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1my_lo hx0.le
      have hdiv : R ≤ ((x.1 * (1 + c)) * (1 - x.1)) / ((x.1 * (1 - x.1)) * (1 - c)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have hsimp : ((x.1 * (1 + c)) * (1 - x.1)) / ((x.1 * (1 - x.1)) * (1 - c)) =
          (1 + c) / (1 - c) := by
        field_simp [hx0.ne', hx1.ne', h1mc_pos.ne']
      linarith
    have hR_ge : Real.exp (-ε) ≤ R := by
      have hnum : (x.1 * (1 - c)) * (1 - x.1) ≤ y.1 * (1 - x.1) :=
        mul_le_mul_of_nonneg_right hy_lo hx1.le
      have hden : x.1 * (1 - y.1) ≤ (x.1 * (1 - x.1)) * (1 + c) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1my_hi hx0.le
      have hdiv : ((x.1 * (1 - c)) * (1 - x.1)) / ((x.1 * (1 - x.1)) * (1 + c)) ≤ R :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have hsimp : ((x.1 * (1 - c)) * (1 - x.1)) / ((x.1 * (1 - x.1)) * (1 + c)) =
          (1 - c) / (1 + c) := by
        field_simp [hx0.ne', hx1.ne', h1pc_pos.ne']
      linarith
    let s : ℝ := Real.log R
    have hs_exp : Real.exp s = R := Real.exp_log hR_pos
    refine ⟨s, ⟨(Real.le_log_iff_exp_le hR_pos).mpr hR_ge,
      (Real.log_le_iff_le_exp hR_pos).mpr hR_le⟩, ?_⟩
    ext1
    rw [logisticFlow_apply_val, hs_exp]
    dsimp [R]
    have hden_R : 1 - x.1 + x.1 * ((y.1 * (1 - x.1)) / (x.1 * (1 - y.1))) ≠ 0 := by
      have hpos : 0 < 1 - x.1 + x.1 * ((y.1 * (1 - x.1)) / (x.1 * (1 - y.1))) := by
        have : 0 < x.1 * ((y.1 * (1 - x.1)) / (x.1 * (1 - y.1))) :=
          mul_pos hx0 (div_pos (mul_pos hy0 hx1) (mul_pos hx0 hy1))
        linarith
      exact hpos.ne'
    field_simp [hx0.ne', hy1.ne', hden_R]
    ring

/-- The logistic flow on `[0, 1]` is not topological expansive (since `0` is a non-isolated
singularity, illustrating Theorem 2). -/
theorem not_isTopologicalExpansiveFlow_logisticFlow :
    ¬ IsTopologicalExpansiveFlow logisticFlow := by
  intro htop
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have h0_sing : z0 ∈ singSet logisticFlow :=
    (mem_singSet_logisticFlow_iff z0).mpr (Or.inl rfl)
  exact not_isolated_zero_logisticFlow
    (((isTopologicalExpansiveFlow_iff_rescaling_and_isolated logisticFlow).mp htop).2 z0 h0_sing)

/-- The logistic flow on `[0, 1]` is not Bowen-Walters expansive. -/
theorem not_isExpansiveFlow_logisticFlow : ¬ IsExpansiveFlow logisticFlow :=
  fun hexp ↦ not_isTopologicalExpansiveFlow_logisticFlow hexp.isTopologicalExpansiveFlow

end LogisticFlow

/-! ### Dynamical isolation at infinity examples -/

section DynamicalIsolationExamples

/-- The horizontal translation flow `ϕ_t(x, y) = (x + t, y)` on `ℝ²` is not dynamically isolated
at infinity (any compact set `K ⊂ ℝ²` is bounded in `y` and misses horizontal orbits with large
`|y|`). -/
theorem not_isDynamicallyIsolatedAtInfinity_translationFlow_prod :
    ¬ IsDynamicallyIsolatedAtInfinity (translationFlow ((1 : ℝ), (0 : ℝ))) := by
  intro hiso
  obtain ⟨K, hK_comp, hK_hit⟩ := isDynamicallyIsolatedAtInfinity_iff_intersects_regular.mp hiso
  obtain ⟨R, hR⟩ := hK_comp.isBounded.exists_norm_le
  let x : ℝ × ℝ := (0, R + 1)
  have hx_reg : x ∉ singSet (translationFlow ((1 : ℝ), (0 : ℝ))) := by
    intro hsing
    have h1 := congrArg Prod.fst (hsing 1)
    simp [x, translationFlow_apply] at h1
  obtain ⟨y, hy_orb, hy_K⟩ := hK_hit x hx_reg
  obtain ⟨t, rfl⟩ := (translationFlow ((1 : ℝ), (0 : ℝ))).mem_orbit_iff.mp hy_orb
  have hnorm_y : ‖translationFlow ((1 : ℝ), (0 : ℝ)) t x‖ ≤ R := hR _ hy_K
  have h_abs_snd : |R + 1| ≤ ‖translationFlow ((1 : ℝ), (0 : ℝ)) t x‖ := by
    simp [x, translationFlow_apply, Real.norm_eq_abs]
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg _) hnorm_y
  rw [abs_of_pos (by linarith)] at h_abs_snd
  linarith

/-- The unit translation flow `ϕ_t(x) = x + t` on `ℝ` is dynamically isolated at infinity (every
orbit intersects the compact singleton `{0}`). -/
theorem isDynamicallyIsolatedAtInfinity_translationFlow_real_one :
    IsDynamicallyIsolatedAtInfinity (translationFlow (1 : ℝ)) := by
  rw [isDynamicallyIsolatedAtInfinity_iff_intersects_regular]
  refine ⟨{0}, isCompact_singleton, fun x _ ↦ ⟨0, ?_, Set.mem_singleton 0⟩⟩
  rw [(translationFlow (1 : ℝ)).mem_orbit_iff]
  refine ⟨-x, ?_⟩
  simp [translationFlow_apply]

/-- The radial flow `ϕ_t(w) = e^t w` on `PuncturedPlane3` is dynamically isolated at infinity:
every orbit intersects the compact unit circle `K = {w : PuncturedPlane3 | ‖w.1‖ = 1}`. -/
theorem isDynamicallyIsolatedAtInfinity_radialPlaneFlow :
    IsDynamicallyIsolatedAtInfinity radialPlaneFlow := by
  rw [isDynamicallyIsolatedAtInfinity_iff_intersects_regular]
  let K : Set PuncturedPlane3 := {w : PuncturedPlane3 | ‖w.1‖ = 1}
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1 ∩ {v | v 2 = 0}
  have hS_comp : IsCompact S := by
    refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).inter_right ?_
    have hz_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) :=
      (continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    exact isClosed_eq hz_cont continuous_const
  have hval_eq : Subtype.val '' K = S := by
    ext v
    simp only [Set.mem_image, K, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, S, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right]
    refine ⟨fun ⟨hv_mem, hv_norm⟩ ↦ ⟨hv_norm, hv_mem.1⟩, fun ⟨hv_norm, hv2⟩ ↦ ⟨⟨hv2, ?_⟩, hv_norm⟩⟩
    by_contra h01
    push Not at h01
    have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    rw [hv_norm, h01.1, h01.2, hv2] at hsq
    norm_num at hsq
  have hK_comp : IsCompact K :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hval_eq ▸ hS_comp)
  refine ⟨K, hK_comp, fun w _ ↦ ?_⟩
  have hw_pos : 0 < ‖w.1‖ := by
    have hsq : 0 < ‖w.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, add_assoc]
      have hz0 : w.1 2 = 0 := w.2.1
      rw [hz0]
      rcases w.2.2 with hx | hy
      · have : 0 < (w.1 0) ^ 2 := sq_pos_of_ne_zero hx
        have : 0 ≤ (w.1 1) ^ 2 := sq_nonneg _
        linarith
      · have : 0 ≤ (w.1 0) ^ 2 := sq_nonneg _
        have : 0 < (w.1 1) ^ 2 := sq_pos_of_ne_zero hy
        linarith
    exact lt_of_le_of_ne (norm_nonneg w.1) (sq_pos_iff.mp hsq).symm
  refine ⟨radialPlaneFlow (-Real.log ‖w.1‖) w,
    radialPlaneFlow.mem_orbit w (-Real.log ‖w.1‖), ?_⟩
  change ‖(radialPlaneFlow (-Real.log ‖w.1‖) w).1‖ = 1
  rw [radialPlaneFlow_apply_val, norm_smul_of_nonneg (Real.exp_nonneg _), Real.exp_neg,
    Real.exp_log hw_pos, inv_mul_cancel₀ hw_pos.ne']

end DynamicalIsolationExamples

/-! ### Compact connected witness with genuine periodic orbit (`AddCircle (1 : ℝ)`) -/

section CircleRotationFlow

/-- Unit-speed rotation flow `ϕ_t(x) = x + t mod 1` on the compact connected circle
`AddCircle (1 : ℝ)`. -/
@[expose] def circleRotationFlow : Flow ℝ (AddCircle (1 : ℝ)) where
  toFun t x := x + (t : AddCircle (1 : ℝ))
  cont' := continuous_snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst)
  map_add' t s x := by
    rw [AddCircle.coe_add, add_comm (t : AddCircle (1 : ℝ)) (s : AddCircle (1 : ℝ)), ← add_assoc]
  map_zero' x := by
    rw [AddCircle.coe_zero, add_zero]

/-- Definitional unfolding of `circleRotationFlow`. -/
lemma circleRotationFlow_def :
    (circleRotationFlow : ℝ → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
      fun (t : ℝ) (x : AddCircle (1 : ℝ)) ↦ x + (t : AddCircle (1 : ℝ)) := rfl

/-- Evaluation of `circleRotationFlow`. -/
@[simp]
lemma circleRotationFlow_apply (t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleRotationFlow t x = x + (t : AddCircle (1 : ℝ)) := rfl

/-- Unit-speed rotation on `AddCircle (1 : ℝ)` is Bowen-Walters expansive. -/
theorem isExpansiveFlow_circleRotationFlow : IsExpansiveFlow circleRotationFlow := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro ε hε
  refine ⟨min (1 / 4) ε, lt_min (by norm_num) hε, fun x y _ _ hα0 hdist ↦ ?_⟩
  have hd0 := hdist 0
  rw [hα0] at hd0
  simp only [circleRotationFlow_apply, AddCircle.coe_zero, add_zero] at hd0
  obtain ⟨r, _, hr⟩ := AddCircle.eq_coe_Ico (y - x)
  let s : ℝ := r - (round r : ℝ)
  have hs_coe : (s : AddCircle (1 : ℝ)) = y - x := by
    dsimp [s]
    rw [← mul_one (round r : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, sub_zero, hr]
  have habs_s : |s| < ε := by
    have hnorm : ‖(r : AddCircle (1 : ℝ))‖ = |s| := by
      simpa [s] using AddCircle.norm_eq (p := (1 : ℝ)) (x := r)
    rw [hr, ← dist_eq_norm, dist_comm] at hnorm
    have hlt : |s| < min (1 / 4) ε := hnorm ▸ hd0
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  refine ⟨s, abs_le.mp habs_s.le, ?_⟩
  rw [circleRotationFlow_apply, hs_coe, add_sub_cancel]

/-- Unit-speed rotation on `AddCircle (1 : ℝ)` is topological expansive. -/
theorem isTopologicalExpansiveFlow_circleRotationFlow :
    IsTopologicalExpansiveFlow circleRotationFlow :=
  isExpansiveFlow_circleRotationFlow.isTopologicalExpansiveFlow

private lemma circleRotationFlow_period_one (x : AddCircle (1 : ℝ)) :
    circleRotationFlow 1 x = x := by
  rw [circleRotationFlow_apply, AddCircle.coe_period, add_zero]

private lemma circleRotationFlow_no_smaller_period (x : AddCircle (1 : ℝ)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (heq : circleRotationFlow s x = x) : False := by
  rw [circleRotationFlow_apply, add_eq_left] at heq
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp heq
  rw [zsmul_eq_mul, mul_one] at hn
  subst hn
  have hn0 : (0 : ℤ) < n := Int.cast_pos.mp hs0
  have hn1 : n < 1 := by exact_mod_cast hs1
  omega

/-- Every point on `AddCircle (1 : ℝ)` is periodic of minimal period `1` under
`circleRotationFlow`. -/
theorem isPeriodicPoint_circleRotationFlow (x : AddCircle (1 : ℝ)) :
    IsPeriodicPoint circleRotationFlow x :=
  ⟨1, zero_lt_one, circleRotationFlow_period_one x,
    fun _ hs0 hs1 heq ↦ circleRotationFlow_no_smaller_period x hs0 hs1 heq⟩

/-- The minimal positive period of every point under `circleRotationFlow` is `1`. -/
theorem minimalPeriod_circleRotationFlow (x : AddCircle (1 : ℝ)) :
    minimalPeriod circleRotationFlow x = 1 :=
  minimalPeriod_eq_of_isLeast zero_lt_one (circleRotationFlow_period_one x)
    (fun _ hs0 hs1 heq ↦ circleRotationFlow_no_smaller_period x hs0 hs1 heq)

private lemma circleRotationFlow_orbit_eq_univ (x : AddCircle (1 : ℝ)) :
    circleRotationFlow.orbit x = Set.univ := by
  ext y
  refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
  rw [circleRotationFlow.mem_orbit_iff]
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (y - x)
  refine ⟨z, ?_⟩
  rw [circleRotationFlow_apply, hz, add_sub_cancel]

/-- For every `t ≥ 1`, `circleRotationFlow` has exactly `1` periodic orbit of period `≤ t`. -/
theorem periodicOrbitCount_circleRotationFlow_eq_one {t : ℝ} (ht : 1 ≤ t) :
    periodicOrbitCount circleRotationFlow t = 1 := by
  rw [periodicOrbitCount_def, periodicOrbitCardIn_def]
  refine le_antisymm (iSup₂_le fun S hS ↦ ?_) ?_
  · have hsub : S ⊆ {Set.univ} := fun O hO ↦ by
      obtain ⟨x, _, rfl, _⟩ := hS O hO
      rw [Finset.mem_singleton]
      exact circleRotationFlow_orbit_eq_univ x
    have hcard : S.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    exact Nat.cast_le.mpr hcard
  · have huniv : IsPeriodicOrbitWithPeriodIn circleRotationFlow (Set.Ioc 0 t) Set.univ :=
      ⟨0, isPeriodicPoint_circleRotationFlow 0, circleRotationFlow_orbit_eq_univ 0, by
        rw [minimalPeriod_circleRotationFlow 0]
        exact ⟨zero_lt_one, ht⟩⟩
    have hle := le_iSup₂ (f := fun (F : Finset (Set (AddCircle (1 : ℝ))))
      (_ : ∀ O ∈ F, IsPeriodicOrbitWithPeriodIn circleRotationFlow (Set.Ioc 0 t) O) ↦
        (F.card : ℕ∞)) {Set.univ} (fun O hO ↦ by
          rw [Finset.mem_singleton.mp hO]
          exact huniv)
    simpa using hle

/-- The exponential growth rate of periodic orbits of `circleRotationFlow` is `0`. -/
theorem periodicOrbitGrowthRate_circleRotationFlow :
    periodicOrbitGrowthRate circleRotationFlow = 0 := by
  rw [periodicOrbitGrowthRate_def]
  have hev : (fun t : ℝ ↦
      (ENNReal.log (periodicOrbitCount circleRotationFlow t : ℝ≥0∞)) / (t : EReal)) =ᶠ[atTop]
      fun _ ↦ (0 : EReal) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [periodicOrbitCount_circleRotationFlow_eq_one ht]
    simp
  rw [limsup_congr hev, limsup_const]

end CircleRotationFlow

end Papers.arxiv_2510_13224
