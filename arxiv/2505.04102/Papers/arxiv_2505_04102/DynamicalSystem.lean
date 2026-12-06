module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lkhamsuren Altangerel, "Tseng's Type
   Methods in Continuous and Discrete Time for Quasi-Variational Inequalities",
   arXiv:2505.04102, https://arxiv.org/abs/2505.04102. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import Papers.arxiv_2505_04102.Preliminaries
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Continuous-Time Tseng Dynamical System for Quasi-Variational Inequalities

Formalization of Section 3 (`Dynamical system of the Tseng type`) of Altangerel
(arXiv:2505.04102v1):

- Definition 2 (`IsEquilibrium`, `IsStableEquilibrium`, `IsExponentiallyStableEquilibrium`)
  for autonomous dynamical systems `ẋ = T(x)` on `[0, ∞)`, formulated directly via genuine global
  forward ODE solutions `ODE.IsGlobalODESolutionIci`;
- Tseng's QVI vector field `tsengField` and equilibrium characterization (`tsengField_eq_zero_iff`);
- Theorem 3.1: global Lipschitz estimate `(1 + λ * L) * (1 + θ)` for `tsengField`, unique global
  solution on `ℝ` (`ODE.globalSolution`) and unique forward global solution on `[0, ∞)`
  (`ODE.IsGlobalODESolutionIci`);
- Theorem 3.2: proof that the source condition `(1 + λ * L) * (1 + θ) < 2` is unsatisfiable on
  every nontrivial Hilbert space (`thm32_hyp_unsatisfiable`), together with the repaired
  non-vacuous exponential stability and convergence theorem under `0 < λ * L < 1` and
  `0 < tsengContDecayRate L ρ l λ`, and an active nontrivial witness on `EuclideanSpace ℝ (Fin 2)`;
- Remark 3: convergence of the time-rescaled system `ẋ(t) = α(t) • tsengField(x(t))` for
  continuous nonnegative `α` with divergent integral `∫ s in 0..t, α s → ∞`.

## Main declarations

- `Papers.arxiv_2505_04102.IsEquilibrium`,
  `Papers.arxiv_2505_04102.IsStableEquilibrium`,
  `Papers.arxiv_2505_04102.IsExponentiallyStableEquilibrium`,
  `Papers.arxiv_2505_04102.tsengMidpoint`,
  `Papers.arxiv_2505_04102.tsengField`,
  `Papers.arxiv_2505_04102.tsengField_eq_zero_iff`,
  `Papers.arxiv_2505_04102.thm31_lipschitz_tsengField`,
  `Papers.arxiv_2505_04102.thm31_existsUnique_globalSolution`,
  `Papers.arxiv_2505_04102.thm31_existsUnique_globalODESolutionIci`,
  `Papers.arxiv_2505_04102.thm32_hyp_unsatisfiable`,
  `Papers.arxiv_2505_04102.tsengContDecayRate`,
  `Papers.arxiv_2505_04102.thm32_inner_tsengField_le`,
  `Papers.arxiv_2505_04102.thm32_exp_converges`,
  `Papers.arxiv_2505_04102.thm32_exponentiallyStable`,
  `Papers.arxiv_2505_04102.thm32_stable`,
  `Papers.arxiv_2505_04102.thm32_nontrivial_witness`,
  `Papers.arxiv_2505_04102.remark3_rescaled_tseng_converges`.

## Source correspondence

- `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`),
  Section 3 (`Dynamical system of the Tseng type`, lines 154–250): eq. `(5)`, Definition 2,
  eq. `(6)`, Theorem 3.1, eq. `(7)`, Theorem 3.2,
  Remark 3.

## Formalization Notes

Theorem 3.2 (line 213) assumes `(1 + λ * L) * (1 + θ) < 2`, which cannot hold on any nontrivial
real Hilbert space when `0 < ρ ≤ L`, `0 ≤ l`, and `0 < λ` (`thm32_hyp_unsatisfiable`). In
addition, line 237 drops a factor of `2` in `‖x - x*‖ ^ 2 = 2 * V(t)`, so `V(t) ≤ V₀ * exp (Λ * t)`
gives norm decay `exp ((Λ / 2) * t)` rather than `exp (Λ * t)`. Theorem 3.2 is repaired via the
sharp non-vacuous decay constant `tsengContDecayRate`.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2505_04102

section StabilityDefs

section EqDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- An equilibrium point `x_star` of the autonomous system `ẋ = T(x)` satisfies `T x_star = 0`. -/
@[expose] def IsEquilibrium (T : H → H) (x_star : H) : Prop :=
  T x_star = 0

/-- Definitional equality for `IsEquilibrium`. -/
theorem isEquilibrium_def (T : H → H) (x_star : H) :
    IsEquilibrium T x_star = (T x_star = 0) :=
  rfl

/-- Logical equivalence unfolding `IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {T : H → H} {x_star : H} :
    IsEquilibrium T x_star ↔ T x_star = 0 :=
  Iff.rfl

end EqDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Lyapunov stability of an equilibrium `x_star` of `ẋ = T(x)` on `[0, ∞)`:
for every `ε > 0`, there exists `δ > 0` such that every `x₀ ∈ ball x_star δ` admits a global
forward ODE solution `x` on `[0, ∞)` with `x 0 = x₀` satisfying `x t ∈ ball x_star ε` for all
`t > 0`. -/
@[expose] def IsStableEquilibrium (T : H → H) (x_star : H) : Prop :=
  IsEquilibrium T x_star ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball x_star δ,
      ∃ x : ℝ → H, ODE.IsGlobalODESolutionIci (fun _ ↦ T) x₀ x ∧
        ∀ t : ℝ, 0 < t → x t ∈ Metric.ball x_star ε

/-- Definitional equality for `IsStableEquilibrium`. -/
theorem isStableEquilibrium_def (T : H → H) (x_star : H) :
    IsStableEquilibrium T x_star =
      (IsEquilibrium T x_star ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball x_star δ,
          ∃ x : ℝ → H, ODE.IsGlobalODESolutionIci (fun _ ↦ T) x₀ x ∧
            ∀ t : ℝ, 0 < t → x t ∈ Metric.ball x_star ε) :=
  rfl

/-- Exponential stability of an equilibrium `x_star` of `ẋ = T(x)` on `[0, ∞)`:
there exist `ε > 0`, `k > 0`, and `δ > 0` such that every global forward ODE solution `x`
starting in `ball x_star ε` satisfies `‖x t - x_star‖ ≤ k * ‖x 0 - x_star‖ * Real.exp (-δ * t)`
for all `t ≥ 0`. -/
@[expose] def IsExponentiallyStableEquilibrium (T : H → H) (x_star : H) : Prop :=
  IsEquilibrium T x_star ∧
    ∃ ε > 0, ∃ k > 0, ∃ δ > 0,
      ∀ (x₀ : H) (x : ℝ → H), x₀ ∈ Metric.ball x_star ε →
        ODE.IsGlobalODESolutionIci (fun _ ↦ T) x₀ x →
        ∀ t : ℝ, 0 ≤ t → ‖x t - x_star‖ ≤ k * ‖x 0 - x_star‖ * Real.exp (-δ * t)

/-- Definitional equality for `IsExponentiallyStableEquilibrium`. -/
theorem isExponentiallyStableEquilibrium_def (T : H → H) (x_star : H) :
    IsExponentiallyStableEquilibrium T x_star =
      (IsEquilibrium T x_star ∧
        ∃ ε > 0, ∃ k > 0, ∃ δ > 0,
          ∀ (x₀ : H) (x : ℝ → H), x₀ ∈ Metric.ball x_star ε →
            ODE.IsGlobalODESolutionIci (fun _ ↦ T) x₀ x →
            ∀ t : ℝ, 0 ≤ t → ‖x t - x_star‖ ≤ k * ‖x 0 - x_star‖ * Real.exp (-δ * t)) :=
  rfl

end StabilityDefs

section TsengDynamicalField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary projected midpoint `y(x) = P_{K x}(x - λ • F x)` in Tseng's QVI vector field. -/
@[expose] noncomputable def tsengMidpoint (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) : H :=
  proj (K x) (hne x) (hclosed x) (hconv x) (x - lam • F x)

/-- Definitional equality for `tsengMidpoint`. -/
theorem tsengMidpoint_def (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) :
    tsengMidpoint K hne hclosed hconv F lam x =
      proj (K x) (hne x) (hclosed x) (hconv x) (x - lam • F x) :=
  rfl

/-- Tseng's QVI dynamical-system vector field
`f(x) = y(x) + λ • (F x - F (y x)) - x` with `y(x) = P_{K x}(x - λ • F x)`. -/
@[expose] noncomputable def tsengField (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) : H :=
  let y := tsengMidpoint K hne hclosed hconv F lam x
  y + lam • (F x - F y) - x

/-- Definitional equality for `tsengField`. -/
theorem tsengField_def (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) :
    tsengField K hne hclosed hconv F lam x =
      tsengMidpoint K hne hclosed hconv F lam x +
        lam • (F x - F (tsengMidpoint K hne hclosed hconv F lam x)) - x :=
  rfl

/-- Equilibrium characterization of Tseng's QVI vector field when `0 < λ` and `λ * L < 1`:
`tsengField x = 0 ↔ IsQVISol K F x`. -/
theorem tsengField_eq_zero_iff {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L lam : ℝ}
    (hLip : IsLipschitzOp L F) (hlam : 0 < lam) (hlamL : lam * L < 1) (x : H) :
    tsengField K hne hclosed hconv F lam x = 0 ↔ IsQVISol K F x := by
  set y := tsengMidpoint K hne hclosed hconv F lam x
  refine ⟨fun hzero ↦ ?_, fun hqvi ↦ ?_⟩
  · have heq : x - y = lam • (F x - F y) := by
      rw [tsengField_def] at hzero
      change y + lam • (F x - F y) - x = 0 at hzero
      have h1 : x = y + lam • (F x - F y) := (sub_eq_zero.mp hzero).symm
      conv_lhs => rw [h1]
      exact add_sub_cancel_left y _
    have hnorm : ‖x - y‖ ≤ (lam * L) * ‖x - y‖ := by
      calc ‖x - y‖ = ‖lam • (F x - F y)‖ := by rw [heq]
        _ = lam * ‖F x - F y‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
        _ ≤ lam * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLip.2 x y) hlam.le
        _ = (lam * L) * ‖x - y‖ := by ring
    have hxy0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    have hyx : y = x := (sub_eq_zero.mp (norm_eq_zero.mp hxy0)).symm
    exact (lemma1_qvi_iff_proj_eq hne hclosed hconv F x hlam).mpr hyx
  · have hyx : y = x := (lemma1_qvi_iff_proj_eq hne hclosed hconv F x hlam).mp hqvi
    rw [tsengField_def]
    change y + lam • (F x - F y) - x = 0
    rw [hyx]
    simp

/-- Global Lipschitz bound for `tsengField` with constant `(1 + λ * L) * (1 + thetaConst L ρ l λ)`.
-/
theorem thm31_lipschitz_tsengField {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 ≤ lam) (x z : H) :
    ‖tsengField K hne hclosed hconv F lam x - tsengField K hne hclosed hconv F lam z‖ ≤
      (1 + lam * L) * (1 + thetaConst L ρ l lam) * ‖x - z‖ := by
  set yx := tsengMidpoint K hne hclosed hconv F lam x
  set yz := tsengMidpoint K hne hclosed hconv F lam z
  have hy_bound : ‖yx - yz‖ ≤ thetaConst L ρ l lam * ‖x - z‖ :=
    lemma3_proj_sub_smul_lipschitz hne hclosed hconv hLip hStrong hK_lip hlam x z
  have hFx_bound : ‖F x - F z‖ ≤ L * ‖x - z‖ := hLip.2 x z
  have hFy_bound : ‖F yx - F yz‖ ≤ L * ‖yx - yz‖ := hLip.2 yx yz
  have hdiff : tsengField K hne hclosed hconv F lam x - tsengField K hne hclosed hconv F lam z =
      (yx - yz) + (z - x) + lam • (F x - F z) + lam • (F yz - F yx) := by
    rw [tsengField_def, tsengField_def]
    change (yx + lam • (F x - F yx) - x) - (yz + lam • (F z - F yz) - z) = _
    rw [smul_sub, smul_sub, smul_sub, smul_sub]
    abel
  calc ‖tsengField K hne hclosed hconv F lam x - tsengField K hne hclosed hconv F lam z‖
      ≤ ‖yx - yz‖ + ‖z - x‖ + ‖lam • (F x - F z)‖ + ‖lam • (F yz - F yx)‖ := by
          rw [hdiff]
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
    _ = ‖yx - yz‖ + ‖x - z‖ + lam * ‖F x - F z‖ + lam * ‖F yx - F yz‖ := by
          rw [norm_sub_rev z x, norm_smul, norm_smul, Real.norm_of_nonneg hlam,
            norm_sub_rev (F yz) (F yx)]
    _ ≤ (1 + lam * L) * ‖x - z‖ + (1 + lam * L) * ‖yx - yz‖ := by
          have h1 : lam * ‖F x - F z‖ ≤ lam * (L * ‖x - z‖) :=
            mul_le_mul_of_nonneg_left hFx_bound hlam
          have h2 : lam * ‖F yx - F yz‖ ≤ lam * (L * ‖yx - yz‖) :=
            mul_le_mul_of_nonneg_left hFy_bound hlam
          linarith
    _ ≤ (1 + lam * L) * ‖x - z‖ + (1 + lam * L) * (thetaConst L ρ l lam * ‖x - z‖) := by
          have h1L : 0 ≤ 1 + lam * L := by linarith [mul_nonneg hlam hLip.1.le]
          nlinarith
    _ = (1 + lam * L) * (1 + thetaConst L ρ l lam) * ‖x - z‖ := by ring

/-- Global existence and uniqueness on `ℝ`: under `L`-Lipschitz continuity and `ρ`-strong
monotonicity of `F`, `0 ≤ l`, `0 < λ`, and uniform `l`-Lipschitzness of `P_{K x}`, Tseng's QVI
dynamical system admits a unique global solution on `ℝ` starting from any `x₀ : H`. -/
theorem thm31_existsUnique_globalSolution {K : H → Set H}
    (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x))
    {F : H → H} {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hl : 0 ≤ l) (hlam : 0 < lam)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (x₀ : H) :
    ∃! x : ℝ → H, x 0 = x₀ ∧ ∀ t : ℝ,
      HasDerivAt x (tsengField K hne hclosed hconv F lam (x t)) t := by
  have hθ_nonneg : 0 ≤ thetaConst L ρ l lam := add_nonneg hl (Real.sqrt_nonneg _)
  have hK_nn : 0 ≤ (1 + lam * L) * (1 + thetaConst L ρ l lam) :=
    mul_nonneg (by linarith [mul_nonneg hlam.le hLip.1.le]) (by linarith)
  let Knn : ℝ≥0 := ⟨(1 + lam * L) * (1 + thetaConst L ρ l lam), hK_nn⟩
  have hvf : LipschitzWith Knn (tsengField K hne hclosed hconv F lam) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact thm31_lipschitz_tsengField hne hclosed hconv hLip hStrong hK_lip hlam.le x y
  refine ⟨ODE.globalSolution (tsengField K hne hclosed hconv F lam) hvf x₀,
    ⟨ODE.globalSolution_zero _ hvf x₀,
      ODE.hasDerivAt_globalSolution (tsengField K hne hclosed hconv F lam) hvf x₀⟩,
    fun y ⟨hy₀, hy⟩ ↦ ?_⟩
  rw [ODE.eq_globalSolution (tsengField K hne hclosed hconv F lam) hvf hy, hy₀]

/-- Forward global existence and uniqueness on `[0, ∞)`: under `L`-Lipschitz continuity and
`ρ`-strong monotonicity of `F`, `0 ≤ l`, `0 < λ`, and uniform `l`-Lipschitzness of `P_{K x}`,
Tseng's QVI dynamical system admits a unique forward global ODE solution
`ODE.IsGlobalODESolutionIci` on `[0, ∞)` from any `x₀ : H`. -/
theorem thm31_existsUnique_globalODESolutionIci {K : H → Set H}
    (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x))
    {F : H → H} {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hl : 0 ≤ l) (hlam : 0 < lam)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (x₀ : H) :
    ∃ x : ℝ → H, ODE.IsGlobalODESolutionIci (fun _ ↦ tsengField K hne hclosed hconv F lam) x₀ x ∧
      ∀ y : ℝ → H, ODE.IsGlobalODESolutionIci (fun _ ↦ tsengField K hne hclosed hconv F lam) x₀ y →
        Set.EqOn y x (Set.Ici 0) := by
  have hθ_nonneg : 0 ≤ thetaConst L ρ l lam := add_nonneg hl (Real.sqrt_nonneg _)
  have hK_nn : 0 ≤ (1 + lam * L) * (1 + thetaConst L ρ l lam) :=
    mul_nonneg (by linarith [mul_nonneg hlam.le hLip.1.le]) (by linarith)
  let Knn : ℝ≥0 := ⟨(1 + lam * L) * (1 + thetaConst L ρ l lam), hK_nn⟩
  have hvf : LipschitzWith Knn (tsengField K hne hclosed hconv F lam) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact thm31_lipschitz_tsengField hne hclosed hconv hLip hStrong hK_lip hlam.le x y
  let f : ℝ → H → H := fun _ ↦ tsengField K hne hclosed hconv F lam
  let Lenv : ℝ → ℝ := fun _ ↦ (1 + lam * L) * (1 + thetaConst L ρ l lam)
  have hL_cont : ContinuousOn Lenv (Set.Ici 0) := continuousOn_const
  have hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u v : H, ‖f t u - f t v‖ ≤ Lenv t * ‖u - v‖ :=
    fun _ _ u v ↦ thm31_lipschitz_tsengField hne hclosed hconv hLip hStrong hK_lip hlam.le u v
  exact ⟨ODE.globalSolution (tsengField K hne hclosed hconv F lam) hvf x₀,
    ⟨(ODE.continuous_globalSolution_apply _ hvf x₀).continuousOn,
      ODE.globalSolution_zero _ hvf x₀,
      fun t _ ↦ (ODE.hasDerivAt_globalSolution _ hvf x₀ t).hasDerivWithinAt⟩,
    fun y hy ↦ ODE.eqOn_of_isGlobalODESolutionIci hL_cont hf_lip hy
      ⟨(ODE.continuous_globalSolution_apply _ hvf x₀).continuousOn,
        ODE.globalSolution_zero _ hvf x₀,
        fun t _ ↦ (ODE.hasDerivAt_globalSolution _ hvf x₀ t).hasDerivWithinAt⟩⟩

end TsengDynamicalField

section Theorem32AndRemark3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unsatisfiability of `(1 + λ * L) * (1 + thetaConst L ρ l λ) < 2`: on every nontrivial real
inner product space `H`, if `F` is `L`-Lipschitz and `ρ`-strongly monotone, `0 ≤ l`, and `0 < λ`,
then `¬ ((1 + λ * L) * (1 + thetaConst L ρ l λ) < 2)`. -/
theorem thm32_hyp_unsatisfiable [Nontrivial H] {L ρ l lam : ℝ} {F : H → H}
    (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) (hl : 0 ≤ l)
    (hlam : 0 < lam) :
    ¬ ((1 + lam * L) * (1 + thetaConst L ρ l lam) < 2) := by
  have hρL := strongMonotonicity_le_lipschitz hLip hStrong
  linarith [two_le_one_add_mul_one_add_thetaConst hStrong.1 hρL hl hlam]

/-- Repaired continuous-time Tseng QVI exponential decay rate:
`c = ((1 - λ * L) * (λ * ρ)) / (1 - λ * L + λ * ρ) - l * √(1 - 2 * λ * ρ + λ ^ 2 * L ^ 2)`.
When `0 < λ * L < 1` and `0 < tsengContDecayRate L ρ l λ`, Tseng's QVI vector field satisfies
`⟪x - x*, f x⟫ ≤ -c * ‖x - x*‖ ^ 2`. -/
@[expose] noncomputable def tsengContDecayRate (L ρ l lam : ℝ) : ℝ :=
  ((1 - lam * L) * (lam * ρ)) / (1 - lam * L + lam * ρ) -
    l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2)

/-- Definitional equality for `tsengContDecayRate`. -/
theorem tsengContDecayRate_def (L ρ l lam : ℝ) :
    tsengContDecayRate L ρ l lam =
      ((1 - lam * L) * (lam * ρ)) / (1 - lam * L + lam * ρ) -
        l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
  rfl

private lemma weighted_sq_sum_ge_mul_add_sq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a * b) / (a + b)) * (u + v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hab : 0 < a + b := add_pos ha hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hab]
  nlinarith [sq_nonneg (a * u - b * v)]

/-- Key Lyapunov dissipation inequality for Tseng's QVI dynamical system: if `x*` solves
`QVI(K, F)`, `F` is `L`-Lipschitz and `ρ`-strongly monotone, `P_{K x}(z)` is uniformly
`l`-Lipschitz in `x`, `0 < λ`, and `λ * L < 1`, then for every `x : H`,
`⟪x - x*, tsengField K hne hclosed hconv F lam x⟫ ≤ -(tsengContDecayRate L ρ l lam) * ‖x - x*‖ ^ 2`.
-/
theorem thm32_inner_tsengField_le [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) {x_star : H} (hx_sol : IsQVISol K F x_star)
    (x : H) :
    inner ℝ (x - x_star) (tsengField K hne hclosed hconv F lam x) ≤
      -(tsengContDecayRate L ρ l lam) * ‖x - x_star‖ ^ 2 := by
  set y := tsengMidpoint K hne hclosed hconv F lam x
  set yh := proj (K x_star) (hne x_star) (hclosed x_star) (hconv x_star) (x - lam • F x)
  have hyh_mem : yh ∈ K x_star := proj_mem (K x_star) (hne x_star) (hclosed x_star) (hconv x_star) _
  have hproj_vi : inner ℝ ((x - lam • F x) - yh) (x_star - yh) ≤ 0 :=
    ((lemma2_proj_char_le hne hclosed hconv x_star (x - lam • F x) yh).mp rfl).2
      x_star hx_sol.mem
  have hcross_yh : -inner ℝ (x - yh) (yh - x_star) ≤ -lam * inner ℝ (F x) (yh - x_star) := by
    have hrew : (x - lam • F x) - yh = (x - yh) - lam • F x := by abel
    have hneg : x_star - yh = -(yh - x_star) := by abel
    rw [hrew, hneg, inner_neg_right, inner_sub_left, real_inner_smul_left] at hproj_vi
    linarith
  have hxstar_vi : 0 ≤ inner ℝ (F x_star) (yh - x_star) := hx_sol.inner_nonneg hyh_mem
  have hFyh_strong : ρ * ‖yh - x_star‖ ^ 2 ≤ inner ℝ (F yh - F x_star) (yh - x_star) := by
    rw [real_inner_comm]
    exact (isStronglyMonotoneOp_iff.mp hStrong).2 yh x_star
  have hFyh_bound : -lam * inner ℝ (F yh) (yh - x_star) ≤ -(lam * ρ) * ‖yh - x_star‖ ^ 2 := by
    have hsplit : inner ℝ (F yh) (yh - x_star) =
        inner ℝ (F yh - F x_star) (yh - x_star) + inner ℝ (F x_star) (yh - x_star) := by
      rw [inner_sub_left]
      ring
    have h1 : ρ * ‖yh - x_star‖ ^ 2 ≤ inner ℝ (F yh) (yh - x_star) := by linarith
    nlinarith
  have hxyh_lip : lam * inner ℝ (x - yh) (F x - F yh) ≤ (lam * L) * ‖x - yh‖ ^ 2 := by
    have hcs := real_inner_le_norm (x - yh) (F x - F yh)
    have hF := hLip.2 x yh
    have hnorm_nn : 0 ≤ ‖x - yh‖ := norm_nonneg _
    have hmul : inner ℝ (x - yh) (F x - F yh) ≤ L * ‖x - yh‖ ^ 2 := by
      calc inner ℝ (x - yh) (F x - F yh) ≤ ‖x - yh‖ * ‖F x - F yh‖ := hcs
        _ ≤ ‖x - yh‖ * (L * ‖x - yh‖) := mul_le_mul_of_nonneg_left hF hnorm_nn
        _ = L * ‖x - yh‖ ^ 2 := by ring
    nlinarith
  set fhat := yh - x + lam • (F x - F yh)
  have hfhat_le : inner ℝ (x - x_star) fhat ≤
      -(1 - lam * L) * ‖x - yh‖ ^ 2 - (lam * ρ) * ‖yh - x_star‖ ^ 2 := by
    have hx_split : x - x_star = (x - yh) + (yh - x_star) := by abel
    have hident : inner ℝ (x - x_star) fhat =
        -‖x - yh‖ ^ 2 - inner ℝ (x - yh) (yh - x_star) +
          lam * inner ℝ (x - yh) (F x - F yh) + lam * inner ℝ (yh - x_star) (F x - F yh) := by
      dsimp only [fhat]
      have h1 : inner ℝ (x - x_star) (yh - x) =
          -‖x - yh‖ ^ 2 - inner ℝ (x - yh) (yh - x_star) := by
        have hneg : yh - x = -(x - yh) := by abel
        rw [hx_split, hneg, inner_add_left, inner_neg_right, inner_neg_right,
          real_inner_self_eq_norm_sq, real_inner_comm (yh - x_star) (x - yh)]
        ring
      have h2 : inner ℝ (x - x_star) (lam • (F x - F yh)) =
          lam * inner ℝ (x - yh) (F x - F yh) + lam * inner ℝ (yh - x_star) (F x - F yh) := by
        rw [hx_split, inner_add_left, real_inner_smul_right, real_inner_smul_right]
      rw [inner_add_right, h1, h2]
      ring
    have hcancel : -lam * inner ℝ (F x) (yh - x_star) +
        lam * inner ℝ (yh - x_star) (F x - F yh) = -lam * inner ℝ (F yh) (yh - x_star) := by
      have hsub : inner ℝ (yh - x_star) (F x - F yh) =
          inner ℝ (F x) (yh - x_star) - inner ℝ (F yh) (yh - x_star) := by
        rw [inner_sub_right, real_inner_comm (yh - x_star) (F x),
          real_inner_comm (yh - x_star) (F yh)]
      rw [hsub]
      ring
    linarith
  have ha_pos : 0 < 1 - lam * L := sub_pos.mpr hlamL
  have hb_pos : 0 < lam * ρ := mul_pos hlam hStrong.1
  have htri : ‖x - x_star‖ ≤ ‖x - yh‖ + ‖yh - x_star‖ := by
    have h := norm_add_le (x - yh) (yh - x_star)
    simpa [sub_add_sub_cancel] using h
  have hsq_tri : ‖x - x_star‖ ^ 2 ≤ (‖x - yh‖ + ‖yh - x_star‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hquad := weighted_sq_sum_ge_mul_add_sq ha_pos hb_pos
    (u := ‖x - yh‖) (v := ‖yh - x_star‖)
  have hcvi_nonneg : 0 ≤ ((1 - lam * L) * (lam * ρ)) / (1 - lam * L + lam * ρ) := by positivity
  have hfhat_norm : inner ℝ (x - x_star) fhat ≤
      -(((1 - lam * L) * (lam * ρ)) / (1 - lam * L + lam * ρ)) * ‖x - x_star‖ ^ 2 := by
    have hmul : (((1 - lam * L) * (lam * ρ)) / (1 - lam * L + lam * ρ)) * ‖x - x_star‖ ^ 2 ≤
        (1 - lam * L) * ‖x - yh‖ ^ 2 + (lam * ρ) * ‖yh - x_star‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq_tri hcvi_nonneg).trans hquad
    linarith
  set pert := (y - yh) - lam • (F y - F yh)
  have hpert_sq : ‖pert‖ ^ 2 ≤
      (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ ^ 2 := by
    have hF_sq : ‖F y - F yh‖ ^ 2 ≤ L ^ 2 * ‖y - yh‖ ^ 2 := by
      have h0 := norm_nonneg (F y - F yh)
      have hL := hLip.2 y yh
      nlinarith
    have hstr := (isStronglyMonotoneOp_iff.mp hStrong).2 y yh
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    nlinarith [sq_nonneg lam]
  have hy_yh : ‖y - yh‖ ≤ l * ‖x - x_star‖ := hK_lip x x_star (x - lam • F x)
  have hpert_norm : ‖pert‖ ≤ l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ := by
    have hstep1 : ‖pert‖ ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (y - yh)) with hy0 | hy_pos
      · have hs : ‖pert‖ ^ 2 ≤ 0 := by simpa [← hy0] using hpert_sq
        have hp0 : ‖pert‖ = 0 := by nlinarith [norm_nonneg pert]
        rw [hp0, ← hy0, mul_zero]
      · have hrad_nn : 0 ≤ 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 := by
          have hpos : 0 < ‖y - yh‖ ^ 2 := sq_pos_of_pos hy_pos
          nlinarith [sq_nonneg ‖pert‖]
        have hrhs_nn : 0 ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ :=
          mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        have hrhs_sq : (Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖) ^ 2 =
            (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
        nlinarith [norm_nonneg pert]
    calc ‖pert‖ ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ := hstep1
      _ ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * (l * ‖x - x_star‖) :=
          mul_le_mul_of_nonneg_left hy_yh (Real.sqrt_nonneg _)
      _ = l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ := by ring
  have hpert_inner : inner ℝ (x - x_star) pert ≤
      l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ ^ 2 := by
    calc inner ℝ (x - x_star) pert ≤ ‖x - x_star‖ * ‖pert‖ := real_inner_le_norm _ _
      _ ≤ ‖x - x_star‖ * (l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖) :=
          mul_le_mul_of_nonneg_left hpert_norm (norm_nonneg _)
      _ = l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ ^ 2 := by ring
  have hsplit_field : tsengField K hne hclosed hconv F lam x = fhat + pert := by
    rw [tsengField_def]
    change y + lam • (F x - F y) - x =
      (yh - x + lam • (F x - F yh)) + ((y - yh) - lam • (F y - F yh))
    rw [smul_sub, smul_sub, smul_sub]
    abel
  rw [hsplit_field, inner_add_right, tsengContDecayRate_def]
  linarith

private lemma existsUnique_qvi_of_tsengContDecayRate_pos [CompleteSpace H] {K : H → Set H}
    (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x))
    {F : H → H} {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (hc_pos : 0 < tsengContDecayRate L ρ l lam) :
    ∃! x_star : H, IsQVISol K F x_star := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨0, ⟨?_, fun y _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y 0⟩
    · obtain ⟨a, ha⟩ := hne 0
      simpa [Subsingleton.elim (0 : H) a] using ha
    · rw [Subsingleton.elim y 0, sub_self, inner_zero_right]
  · have hρL : ρ ≤ L := strongMonotonicity_le_lipschitz hLip hStrong
    have hl : 0 ≤ l := by
      obtain ⟨a, b, hab⟩ := exists_pair_ne H
      have hnorm : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK_lip a b 0)) hnorm
    have hl_lt : l < 1 / (L / ρ) := by
      by_contra hge
      push Not at hge
      have hL : 0 < L := hLip.1
      have hρ : 0 < ρ := hStrong.1
      set t : ℝ := lam * L
      set u : ℝ := lam * ρ
      have ht_pos : 0 < t := mul_pos hlam hL
      have ht_lt : t < 1 := hlamL
      have hu_pos : 0 < u := mul_pos hlam hρ
      have hu_le : u ≤ t := mul_le_mul_of_nonneg_left hρL hlam.le
      have h1u_pos : 0 < 1 - u := by linarith
      have hrad_ge : (1 - u) ^ 2 ≤ 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 := by
        have : 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 - (1 - u) ^ 2 = (t - u) * (t + u) := by
          dsimp only [t, u]
          ring
        nlinarith
      have hsqrt_ge : 1 - u ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
        Real.le_sqrt_of_sq_le hrad_ge
      have hinv_eq : 1 / (L / ρ) = u / t := by
        dsimp only [t, u]
        field_simp
      have hl_ge : u / t ≤ l := hinv_eq ▸ hge
      have hprod_ge : (u / t) * (1 - u) ≤
          l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
        mul_le_mul hl_ge hsqrt_ge h1u_pos.le hl
      have hc' : l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) <
          ((1 - t) * u) / (1 - t + u) := by
        have := hc_pos
        rw [tsengContDecayRate_def] at this
        dsimp only [t, u]
        linarith
      have hlt_frac : (u / t) * (1 - u) < ((1 - t) * u) / (1 - t + u) :=
        lt_of_le_of_lt hprod_ge hc'
      have h1tu_pos : 0 < 1 - t + u := by linarith
      have hmul_lt : u * (1 - u) * (1 - t + u) < (1 - t) * u * t := by
        have h1 := (mul_lt_mul_iff_of_pos_right (mul_pos ht_pos h1tu_pos)).mpr hlt_frac
        have eq1 : (u / t) * (1 - u) * (t * (1 - t + u)) = u * (1 - u) * (1 - t + u) := by
          field_simp
        have eq2 : ((1 - t) * u) / (1 - t + u) * (t * (1 - t + u)) = (1 - t) * u * t := by
          field_simp
        linarith
      have hdiff_pos : 0 < u * ((1 - t) ^ 2 + u * (t - u)) := by
        have hpos_in : 0 < (1 - t) ^ 2 + u * (t - u) := by
          nlinarith [sq_pos_of_pos (sub_pos.mpr ht_lt),
            mul_nonneg hu_pos.le (sub_nonneg.mpr hu_le)]
        exact mul_pos hu_pos hpos_in
      have hid : u * (1 - u) * (1 - t + u) - (1 - t) * u * t =
          u * ((1 - t) ^ 2 + u * (t - u)) := by
        ring
      linarith
    exact remark2_existsUnique_qvi hne hclosed hconv hLip hStrong hρL hl hl_lt hK_lip

/-- Repaired exponential convergence of Tseng's QVI dynamical system: if `0 < λ`, `λ * L < 1`,
and `0 < c := tsengContDecayRate L ρ l λ`, then `QVI(K, F)` has a unique solution `x*`, and
every forward global ODE solution `x` satisfies `‖x t - x*‖ ≤ ‖x₀ - x*‖ * Real.exp (-c * t)`
for all `t ≥ 0` and converges to `x*` as `t → ∞`. -/
theorem thm32_exp_converges [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1)
    (hc_pos : 0 < tsengContDecayRate L ρ l lam)
    {x₀ : H} {x : ℝ → H}
    (hx_ode : ODE.IsGlobalODESolutionIci (fun _ ↦ tsengField K hne hclosed hconv F lam) x₀ x) :
    ∃ x_star : H,
      IsQVISol K F x_star ∧
      (∀ y : H, IsQVISol K F y → y = x_star) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖x t - x_star‖ ≤ ‖x₀ - x_star‖ * Real.exp (-tsengContDecayRate L ρ l lam * t)) ∧
      Filter.Tendsto x Filter.atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_sol, huniq⟩ := existsUnique_qvi_of_tsengContDecayRate_pos hne hclosed hconv
    hLip hStrong hK_lip hlam hlamL hc_pos
  let c := tsengContDecayRate L ρ l lam
  let V : ℝ → ℝ := fun s ↦ ‖x s - x_star‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * inner ℝ (x s - x_star) (tsengField K hne hclosed hconv F lam (x s))
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    (hx_ode.continuousOn.sub continuousOn_const).norm.pow 2
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hd : HasDerivWithinAt (fun u ↦ x u - x_star)
        (tsengField K hne hclosed hconv F lam (x s)) (Set.Ici s) s :=
      (hx_ode.hasDerivWithinAt_Ici hs).sub_const x_star
    exact ODE.hasDerivWithinAt_norm_sq hd
  have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(2 * c) * ‖x s - x_star‖ ^ 2 := by
    intro s _
    have hinner := thm32_inner_tsengField_le hne hclosed hconv hLip hStrong hK_lip hlam hlamL
      hx_sol (x s)
    dsimp only [V', c]
    linarith
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖x t - x_star‖ ≤ ‖x₀ - x_star‖ * Real.exp (-c * t) := by
    intro t ht
    have hlyap := ODE.quadraticLyapunov_exp_decay (a := 0) (c₁ := 1) (c₂ := 1) (c₃ := 2 * c)
      one_pos one_pos (by linarith) hV_cont hV_deriv
      (fun s _ ↦ by simp [V]) (fun s _ ↦ by simp [V]) hV_dec ht
    have hnorm : ‖x t - x_star‖ ≤
        1 * ‖x 0 - x_star‖ * Real.exp (-(2 * c / (2 * 1)) * (t - 0)) := by
      simpa only [div_one, Real.sqrt_one] using hlyap.2
    rw [hx_ode.apply_zero, one_mul, sub_zero] at hnorm
    have heq : -(2 * c / (2 * 1)) * t = -c * t := by ring
    rwa [heq] at hnorm
  refine ⟨x_star, hx_sol, huniq, hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun t : ℝ ↦ ‖x₀ - x_star‖ * Real.exp (-c * t)) Filter.atTop
      (𝓝 (‖x₀ - x_star‖ * 0)) := by
    refine Filter.Tendsto.const_mul _ ?_
    have hneg : Filter.Tendsto (fun t : ℝ ↦ -c * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
    exact Real.tendsto_exp_atBot.comp hneg
  rw [mul_zero] at hlim
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hbound t ht) hlim

/-- Exponential stability of `x_star` for Tseng's QVI dynamical system. -/
theorem thm32_exponentiallyStable [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1)
    (hc_pos : 0 < tsengContDecayRate L ρ l lam)
    {x_star : H} (hx_sol : IsQVISol K F x_star) :
    IsExponentiallyStableEquilibrium (tsengField K hne hclosed hconv F lam) x_star := by
  refine ⟨(tsengField_eq_zero_iff hne hclosed hconv hLip hlam hlamL x_star).mpr hx_sol,
    1, one_pos, 1, one_pos, tsengContDecayRate L ρ l lam, hc_pos, ?_⟩
  intro x₀ x _ hx_ode t ht
  rw [one_mul, hx_ode.apply_zero]
  obtain ⟨x_star', _, huniq, hbound, _⟩ :=
    thm32_exp_converges hne hclosed hconv hLip hStrong hK_lip hlam hlamL hc_pos hx_ode
  obtain rfl := huniq x_star hx_sol
  exact hbound t ht

/-- Lyapunov stability of `x_star` for Tseng's QVI dynamical system. -/
theorem thm32_stable [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) (hl : 0 ≤ l)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1)
    (hc_pos : 0 < tsengContDecayRate L ρ l lam)
    {x_star : H} (hx_sol : IsQVISol K F x_star) :
    IsStableEquilibrium (tsengField K hne hclosed hconv F lam) x_star := by
  refine ⟨(tsengField_eq_zero_iff hne hclosed hconv hLip hlam hlamL x_star).mpr hx_sol,
    fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ ↦ ?_⟩⟩
  obtain ⟨x, hx_ode, -⟩ := thm31_existsUnique_globalODESolutionIci hne hclosed hconv hLip hStrong
    hl hlam hK_lip x₀
  refine ⟨x, hx_ode, fun t ht ↦ ?_⟩
  obtain ⟨x_star', _, huniq, hbound, _⟩ :=
    thm32_exp_converges hne hclosed hconv hLip hStrong hK_lip hlam hlamL hc_pos hx_ode
  obtain rfl := huniq x_star hx_sol
  have hdec := hbound t ht.le
  have hexp_le : Real.exp (-tsengContDecayRate L ρ l lam * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hdist : dist (x t) x_star ≤ dist x₀ x_star := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hdec.trans (mul_le_of_le_one_right (norm_nonneg _) hexp_le)
  exact hdist.trans_lt (by simpa [Metric.mem_ball] using hx₀)

/-- Active nontrivial joint-domain witness for the continuous-time Tseng QVI dynamical system on
`EuclideanSpace ℝ (Fin 2)` with `F(z₀, z₁) = (2 z₀, 3 z₁)` (`L = 3`, `ρ = 2`), moving unit ball
`K(z) = (1 / 10) • z +ᵥ closedBall 0 1` (`l = 1 / 10`), and step size `λ = 1 / 4`:
`tsengContDecayRate 3 2 (1 / 10) (1 / 4) > 0`, every trajectory `ODE.IsGlobalODESolutionIci`
converges exponentially to the unique QVI equilibrium, and the equilibrium is exponentially
stable. -/
theorem thm32_nontrivial_witness :
    0 < tsengContDecayRate 3 2 (1 / 10) (1 / 4) ∧
      ∃ x_star : EuclideanSpace ℝ (Fin 2),
        IsQVISol
          (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]) x_star ∧
        (∃ (hne : _) (hclosed : _) (hconv : _),
          IsExponentiallyStableEquilibrium
            (tsengField
              (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
              hne hclosed hconv
              (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]) (1 / 4))
            x_star ∧
          ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
            ODE.IsGlobalODESolutionIci
              (fun _ ↦ tsengField
                (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
                hne hclosed hconv
                (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]) (1 / 4))
              x₀ x ∧
            (∀ t : ℝ, 0 ≤ t →
              ‖x t - x_star‖ ≤ ‖x₀ - x_star‖ *
                Real.exp (-tsengContDecayRate 3 2 (1 / 10) (1 / 4) * t)) ∧
            Filter.Tendsto x Filter.atTop (𝓝 x_star)) := by
  have hc_pos : 0 < tsengContDecayRate 3 2 (1 / 10) (1 / 4) := by
    rw [tsengContDecayRate_def]
    have hsqrt : Real.sqrt (1 - 2 * (1 / 4 : ℝ) * 2 + (1 / 4 : ℝ) ^ 2 * 3 ^ 2) < 4 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hfrac : ((1 - (1 / 4 : ℝ) * 3) * ((1 / 4 : ℝ) * 2)) /
        (1 - (1 / 4 : ℝ) * 3 + (1 / 4 : ℝ) * 2) = 1 / 6 := by
      norm_num
    linarith
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let K : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ B
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have hB_conv : Convex ℝ B := convex_closedBall 0 1
  have hne : ∀ x, (K x).Nonempty := fun x ↦ Optimization.nonempty_vadd hB_ne ((1 / 10 : ℝ) • x)
  have hclosed : ∀ x, IsClosed (K x) := fun x ↦
    (Optimization.isComplete_vadd hB_closed.isComplete ((1 / 10 : ℝ) • x)).isClosed
  have hconv : ∀ x, Convex ℝ (K x) := fun x ↦ hB_conv.vadd ((1 / 10 : ℝ) • x)
  have hLip : IsLipschitzOp (3 : ℝ) F := by
    refine ⟨by norm_num, fun x y ↦ ?_⟩
    have hsq : ‖F x - F y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, F, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      nlinarith
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have hStrong : IsStronglyMonotoneOp (2 : ℝ) F := by
    refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.isValue, PiLp.sub_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, F,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ (1 / 10 : ℝ) * ‖x - y‖ := by
    intro x y z
    have h := Optimization.norm_hilbertProjection_vadd_sub_le hB_ne hB_closed.isComplete hB_conv
      ((1 / 10 : ℝ) • x) ((1 / 10 : ℝ) • y) z (hne x) (hclosed x).isComplete (hconv x)
      (hne y) (hclosed y).isComplete (hconv y)
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  obtain ⟨x_star, hx_sol, -⟩ :=
    Optimization.existsUnique_isQuasiVariationalInequalitySol_fin2_witness
  have hexp : IsExponentiallyStableEquilibrium (tsengField K hne hclosed hconv F (1 / 4)) x_star :=
    thm32_exponentiallyStable hne hclosed hconv hLip hStrong hK_lip
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) * 3 < 1) hc_pos hx_sol
  refine ⟨hc_pos, x_star, hx_sol, hne, hclosed, hconv, hexp, fun x₀ ↦ ?_⟩
  obtain ⟨x, hx_ode, -⟩ := thm31_existsUnique_globalODESolutionIci hne hclosed hconv hLip hStrong
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) < 1 / 4) hK_lip x₀
  obtain ⟨x_star', _, huniq, hbound, htend⟩ := thm32_exp_converges hne hclosed hconv hLip hStrong
    hK_lip (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) * 3 < 1) hc_pos hx_ode
  obtain rfl := huniq x_star hx_sol
  exact ⟨x, hx_ode, hbound, htend⟩

/-- Convergence of the time-rescaled Tseng dynamical system: for any continuous nonnegative scaling
`α : ℝ → ℝ` on `[0, ∞)` with `∫ s in (0 : ℝ)..t, α s → ∞` as `t → ∞`, `QVI(K, F)` has a unique
solution `x*`, the rescaled system `ẋ(t) = α(t) • tsengField ... (x(t))` admits a unique global
forward solution on `[0, ∞)`, and every global forward solution `x` satisfies
`‖x t - x*‖ ≤ ‖x₀ - x*‖ * Real.exp (-c * ∫ s in (0 : ℝ)..t, α s)` for all `t ≥ 0` and converges
to `x*`. -/
theorem remark3_rescaled_tseng_converges [CompleteSpace H] {K : H → Set H}
    (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x))
    {F : H → H} {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hl : 0 ≤ l)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1)
    (hc_pos : 0 < tsengContDecayRate L ρ l lam)
    {α : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Ici 0)) (hα_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ α t)
    (hα_div : Filter.Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, α s) Filter.atTop Filter.atTop)
    (x₀ : H) :
    ∃ x_star : H,
      IsQVISol K F x_star ∧
      (∀ y : H, IsQVISol K F y → y = x_star) ∧
      (∃ x : ℝ → H,
        ODE.IsGlobalODESolutionIci (fun t u ↦ α t • tsengField K hne hclosed hconv F lam u) x₀ x ∧
        ∀ y : ℝ → H,
          ODE.IsGlobalODESolutionIci
            (fun t u ↦ α t • tsengField K hne hclosed hconv F lam u) x₀ y →
          Set.EqOn y x (Set.Ici 0)) ∧
      (∀ x : ℝ → H,
        ODE.IsGlobalODESolutionIci (fun t u ↦ α t • tsengField K hne hclosed hconv F lam u) x₀ x →
        (∀ t : ℝ, 0 ≤ t →
          ‖x t - x_star‖ ≤
            ‖x₀ - x_star‖ * Real.exp (-tsengContDecayRate L ρ l lam * ∫ s in (0 : ℝ)..t, α s)) ∧
        Filter.Tendsto x Filter.atTop (𝓝 x_star)) := by
  obtain ⟨x_star, hx_sol, huniq⟩ := existsUnique_qvi_of_tsengContDecayRate_pos hne hclosed hconv
    hLip hStrong hK_lip hlam hlamL hc_pos
  let c := tsengContDecayRate L ρ l lam
  let M : ℝ := (1 + lam * L) * (1 + thetaConst L ρ l lam)
  let f : ℝ → H → H := fun t u ↦ α t • tsengField K hne hclosed hconv F lam u
  let Lenv : ℝ → ℝ := fun t ↦ α t * M
  have hθ_nn : 0 ≤ thetaConst L ρ l lam := add_nonneg hl (Real.sqrt_nonneg _)
  have hM_nn : 0 ≤ M := mul_nonneg (by linarith [mul_nonneg hlam.le hLip.1.le]) (by linarith)
  have hf_cont : ∀ u : H, ContinuousOn (fun t ↦ f t u) (Set.Ici 0) := fun u ↦
    hα_cont.smul continuousOn_const
  have hL_cont : ContinuousOn Lenv (Set.Ici 0) := hα_cont.mul continuousOn_const
  have hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u v : H, ‖f t u - f t v‖ ≤ Lenv t * ‖u - v‖ := by
    intro t ht u v
    dsimp only [f, Lenv, M]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hα_nonneg t ht)]
    have hvf := thm31_lipschitz_tsengField hne hclosed hconv hLip hStrong hK_lip hlam.le u v
    calc α t * ‖tsengField K hne hclosed hconv F lam u -
            tsengField K hne hclosed hconv F lam v‖
        ≤ α t * ((1 + lam * L) * (1 + thetaConst L ρ l lam) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hvf (hα_nonneg t ht)
      _ = α t * ((1 + lam * L) * (1 + thetaConst L ρ l lam)) * ‖u - v‖ := by ring
  obtain ⟨x, hx_ode, hx_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci hL_cont hf_cont hf_lip x₀
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, α s
  let V : ℝ → ℝ := fun t ↦ ‖x t - x_star‖ ^ 2
  let V' : ℝ → ℝ := fun t ↦ 2 * inner ℝ (x t - x_star) (f t (x t))
  let W : ℝ → ℝ := fun t ↦ V t * Real.exp (2 * c * A t)
  have hA_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt A (α t) (Set.Ici 0) t := by
    intro t ht
    let T : ℝ := t + 1
    have ht_mem : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht_mem⟩
    have hcont_Icc : ContinuousOn α (Set.Icc 0 T) := hα_cont.mono Set.Icc_subset_Ici_self
    have hint_int : IntervalIntegrable α volume 0 t :=
      (hα_cont.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    have hprim : HasDerivWithinAt A (α t) (Set.Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint_int
        (hcont_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hcont_Icc t ht_mem)
    exact hprim.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0)
      (Iio_mem_nhds (by linarith))) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
  have hV_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Set.Ici 0) t := by
    intro t ht
    have hd : HasDerivWithinAt (fun u ↦ x u - x_star) (f t (x t)) (Set.Ici 0) t :=
      (hx_ode.hasDerivWithinAt ht).sub_const x_star
    have hsq : HasDerivWithinAt (fun u ↦ inner ℝ (x u - x_star) (x u - x_star))
        (inner ℝ (x t - x_star) (f t (x t)) + inner ℝ (f t (x t)) (x t - x_star))
        (Set.Ici 0) t :=
      hd.inner ℝ hd
    have hsq' : HasDerivWithinAt V
        (inner ℝ (x t - x_star) (f t (x t)) + inner ℝ (f t (x t)) (x t - x_star))
        (Set.Ici 0) t := by
      simpa only [V, real_inner_self_eq_norm_sq] using hsq
    exact hsq'.congr_deriv (by
      dsimp only [V']
      rw [real_inner_comm (f t (x t)) (x t - x_star)]
      ring)
  have hW_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt W
        ((V' t + 2 * c * α t * V t) * Real.exp (2 * c * A t)) (Set.Ici 0) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (2 * c * A u))
        (Real.exp (2 * c * A t) * (2 * c * α t)) (Set.Ici 0) t :=
      ((hA_deriv t ht).const_mul (2 * c)).exp
    have hmul := (hV_deriv t ht).mul hexp
    exact hmul.congr_deriv (by ring)
  have hW_nonpos : ∀ t ∈ Set.Ici (0 : ℝ),
      (V' t + 2 * c * α t * V t) * Real.exp (2 * c * A t) ≤ 0 := by
    intro t ht
    have hinner := thm32_inner_tsengField_le hne hclosed hconv hLip hStrong hK_lip hlam hlamL
      hx_sol (x t)
    have hV' : V' t ≤ -(2 * c * α t * V t) := by
      dsimp only [V', f, V, c]
      rw [real_inner_smul_right]
      have hmul := mul_le_mul_of_nonneg_left hinner (hα_nonneg t ht)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hW_le : ∀ t : ℝ, 0 ≤ t → W t ≤ W 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    · have hW_cont : ContinuousOn W (Set.Icc 0 t) := by
        have hV_c : ContinuousOn V (Set.Icc 0 t) :=
          ((hx_ode.continuousOn.sub continuousOn_const).norm.pow 2).mono Set.Icc_subset_Ici_self
        have hA_c : ContinuousOn A (Set.Icc 0 t) := fun s hs ↦
          (hA_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
        have hexp_c : ContinuousOn (fun s ↦ Real.exp (2 * c * A s)) (Set.Icc 0 t) :=
          Real.continuous_exp.continuousOn.comp (hA_c.const_mul (2 * c)) (fun _ _ ↦ Set.mem_univ _)
        exact hV_c.mul hexp_c
      have hW_d : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt W ((V' s + 2 * c * α s * V s) * Real.exp (2 * c * A s)) s := by
        intro s hs
        exact (hW_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
        (convex_Icc 0 t) hW_cont (fun s hs ↦ (hW_d s (by
          simpa [interior_Icc] using hs)).hasDerivWithinAt)
        (fun s hs ↦ hW_nonpos s (by
          have hs' : s ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hs
          exact hs'.1.le))
      exact hanti (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Set.Icc 0 t) ⟨ht, le_rfl⟩ ht
  have hnorm_bound : ∀ t : ℝ, 0 ≤ t →
      ‖x t - x_star‖ ≤ ‖x₀ - x_star‖ * Real.exp (-c * A t) := by
    intro t ht
    have hWt := hW_le t ht
    have hW0 : W 0 = ‖x₀ - x_star‖ ^ 2 := by
      simp [W, V, A, hx_ode.apply_zero]
    rw [hW0] at hWt
    have hV_le : V t ≤ ‖x₀ - x_star‖ ^ 2 * Real.exp (-2 * c * A t) := by
      calc V t = W t * Real.exp (-(2 * c * A t)) := by
              simp [W, mul_assoc, ← Real.exp_add]
        _ ≤ ‖x₀ - x_star‖ ^ 2 * Real.exp (-(2 * c * A t)) :=
              mul_le_mul_of_nonneg_right hWt (Real.exp_pos _).le
        _ = ‖x₀ - x_star‖ ^ 2 * Real.exp (-2 * c * A t) := by
              congr 1
              ring_nf
    have hsq : ‖x t - x_star‖ ^ 2 ≤ (‖x₀ - x_star‖ * Real.exp (-c * A t)) ^ 2 := by
      calc ‖x t - x_star‖ ^ 2 = V t := rfl
        _ ≤ ‖x₀ - x_star‖ ^ 2 * Real.exp (-2 * c * A t) := hV_le
        _ = (‖x₀ - x_star‖ * Real.exp (-c * A t)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            ring
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  have htend : Filter.Tendsto x Filter.atTop (𝓝 x_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ‖x₀ - x_star‖ * Real.exp (-c * A t))
        Filter.atTop (𝓝 (‖x₀ - x_star‖ * 0)) := by
      refine Filter.Tendsto.const_mul _ ?_
      have hmul_top : Filter.Tendsto (fun t : ℝ ↦ c * A t) Filter.atTop Filter.atTop :=
        hα_div.const_mul_atTop hc_pos
      have hneg : Filter.Tendsto (fun t : ℝ ↦ -c * A t) Filter.atTop Filter.atBot := by
        simpa only [neg_mul, Function.comp_def] using Filter.tendsto_neg_atTop_atBot.comp hmul_top
      exact Real.tendsto_exp_atBot.comp hneg
    rw [mul_zero] at hlim
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnorm_bound t ht) hlim
  refine ⟨x_star, hx_sol, huniq, ⟨x, hx_ode, hx_uniq⟩, fun y hy_ode ↦ ?_⟩
  have heq_on : Set.EqOn y x (Set.Ici 0) := hx_uniq y hy_ode
  refine ⟨fun t ht ↦ ?_, htend.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
    (heq_on ht).symm)⟩
  simpa only [heq_on ht] using hnorm_bound t ht

end Theorem32AndRemark3

end Papers.arxiv_2505_04102

end
